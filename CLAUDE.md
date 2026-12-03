# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

Loogle is a search tool for Lean/Mathlib declarations. It is available as a CLI binary, an in-Lean `#find` command, and a web service (`server.py`, which also backs the Zulip bot).

## Commands

```bash
lake build                 # builds .lake/build/bin/loogle (default target)
lake test                  # compiles Tests.lean; tests are #guard_msgs blocks, so a mismatch is a build error
./tests/run.sh             # end-to-end CLI tests; needs `lake build` first
python3 frontend-tests/test_server.py   # server.py tests against a mocked backend (no Lean needed)
python3 -m unittest frontend-tests.test_server.SingleWorkerTests.test_normal_query_returns_hit -v   # one frontend test (run from repo root)
```

CI (`.github/workflows/ci.yml`) runs `lean-action`, which runs build and test, then `tests/run.sh` and the frontend tests.

`tests/run.sh` compares exact stdout/stderr, **including build warnings**. A new linter warning in loogle's own sources therefore breaks the `lake-exe` scenario, because that scenario builds loogle as a dependency. The two sub-projects `tests/lake-env` (runs the binary via `lake env`) and `tests/lake-exe` (requires loogle and runs `lake exe loogle`) each have their own `lean-toolchain`.

Running the binary by hand against a project: `lake env /path/to/loogle/.lake/build/bin/loogle --module MyMod "<query>"` from inside that project. Use `--index-mode none` to skip the on-disk index.

## Toolchain coupling

The binary can only read `.olean` files built with the **same Lean version** it was built with. To search a project, copy that project's `lean-toolchain` into this checkout and rebuild.

## Architecture

**Build layout (`lakefile.lean`).** The `Loogle` lib and the `Seccomp` lib are `precompileModules := true`. This is required: `Loogle/Parsers.lean` registers `⊢ T` / `|- T` as `@[builtin_term_parser]`, and those parsers only become visible to other modules through shared-library loading. The `(⊢ $s)` quotation patterns in `Loogle/Find.lean` depend on them at compile time. For the same reason the exe entry point (`LoogleMain.lean`) is a separate top-level module outside the lib; putting it inside the lib would create a build cycle. Lake-based CLI parsing also lives there, so the precompiled lib does not depend on `libLake_shared`. All sources use the Lean `module` system (`public import`, `@[expose] public section`).

**Search core (`Loogle/Find.lean`).** `Find.find` takes the comma-separated filters of a query: names, `"name fragments"`, term patterns, and `⊢` conclusion patterns. It intersects candidate sets from two indexes:
- `NameRel`: maps each constant to the declarations whose type mentions it. This is the primary index.
- `SuffixTrie`: lowercase suffixes of declaration names, used for queries made only of name fragments.

Both indexes live in `DeclCache2` (`Loogle/Cache.lean`, a local copy of the Batteries cache scaffolding), which splits imported declarations from local ones. Auto-generated declarations are filtered out by `Loogle/BlackListed.lean`, which follows doc-gen4's rules. On failure, `find` also produces "Maybe you meant" suggestions (qualified names, quoted fragments), which are rendered back to query syntax.

**Two front ends over the same `find`:**
- `Loogle/FindCommand.lean`: the in-Lean `#find` command. It uses a process-wide `initialize cachedIndex` and supports options like `find.showTypes` and `find.excludeTheorems`. `Tests.lean` exercises this path and first wipes the imported part of the cache so that results are self-contained.
- `Loogle.lean` + `LoogleMain.lean`: the binary. `work` imports `--module` using `--path`, then `LEAN_PATH`, then the compile-time search path. It then loads or builds the on-disk index, which is a pickled `(depHash, NameRel, SuffixTrie)` stored next to the root module's `.olean` as `.loogle-index`. Freshness is checked against the Lake `.trace` depHash, and `--index-mode use|read|write|none` controls this. After that it warms the caches, calls `Seccomp.enable`, and only then serves queries. Seccomp is a no-op unless the build ran with `LOOGLE_SECCOMP` set, which links `loogle_seccomp.c`. Any new work at query time must stay within the allowed syscalls, so threads and file access belong before `Seccomp.enable`. If a query fails to parse, `parseQuery` retries it with each top-level filter that is a lone keyword (`repeat`, `def`) written as an escaped name (`«repeat»`, see `Loogle.escapeKeywords`), and puts a note in front of the answer.

**Interactive protocol.** `--interactive` prints `Loogle is ready.` and then answers one query per stdin line. With `--json-requests`, each line is `{"query": ..., "exclude_theorems": ..., "offset": ...}`, where `offset` skips that many sorted hits (paging for the web UI's "Show more" button). Every input line, including malformed ones, gets exactly one output line.

**Web server (`server.py`).** This is a stdlib-only HTTP server; `prometheus_client` is optional. It must run from the repo root because it serves `blurb.html`, `loogle.png`, etc. from the working directory. It keeps a pool of `--workers` long-lived subprocesses running `loogle --json --interactive --json-requests`, launched via `lake -d <project-dir> env` when `--project-dir` is given. It waits for the greeting before adding a worker to the pool. When all workers are busy it returns 503 instead of queueing. It restarts a worker on crash, SIGSYS (exit -31 means a seccomp violation), or no response. Arguments after `--` are forwarded to the binary. **The server and the binary share this protocol, so they must be deployed together.** Endpoints: `/?q=` (HTML), `/json?q=` (JSON), POST for the Zulip bot, `&exclude_theorems=on`, and `/opensearch.xml` (browser search-engine descriptor; its absolute URLs come from `--public-url`, or else from the request's `Host`/`X-Forwarded-Proto`). `frontend-tests/mock-loogle.py` imitates the binary's protocol, and specific query strings (`crash`, `sandbox`, `block <fifo>`, `error`) trigger failure modes, and `many <n>` returns `n` paged hits.

The CDN JS/CSS versions and SRI hashes embedded in `server.py` are updated with the `/bump-js-deps` command (`.claude/commands/bump-js-deps.md`).

## This checkout

Two remotes (a triangular setup):
- `upstream` is `nomeata/loogle`, which this account cannot push to. Fetching from it is restricted to `master`.
- `origin` is the user's fork `felixpernegger/loogle` and is `remote.pushDefault`, so `git push` goes there. The fork's `master` mirrors local `master`. The fork also has an old `exclude-theorems` branch.
- Local `master` carries this user's commits on top of `upstream/master`: the exclude-theorems feature, "Show more" paging in the web UI, and a toolchain bump to match the mathlib it serves.
- `master` tracks `upstream/master` and `branch.master.rebase` is set, so `git pull` fetches upstream and rebases the local commits onto it. After such a rebase, publish with `git push --force-with-lease origin master`. Expect conflicts in `lean-toolchain` whenever upstream bumps its toolchain; keep the version that matches the mathlib being served.

The untracked `launch-loogle-mathlib.sh` starts `server.py` on port 8088 against `~/Documents/mathlib4`. Its `lean-toolchain` must match this checkout's.
