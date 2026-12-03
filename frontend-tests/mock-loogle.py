#!/usr/bin/env python3
"""Mock loogle backend for testing server.py.

Speaks the same line-based JSON protocol as
`loogle --json --interactive --json-requests`: prints `Loogle is ready.` on
stdout, then for each newline-terminated JSON request
(`{"query": ..., "exclude_kinds": [...], "offset": ..., ...}`) read from stdin, writes one
JSON line to stdout.

Pass to server.py with `--loogle-bin ./mock-loogle.py`. Any --json /
--interactive / other args are accepted and ignored.

Special query strings (matched verbatim) trigger specific behaviours:

  block <path>     Open <path> for reading and block until a writer attaches
                   *and* sends at least one byte. The test driver creates
                   <path> as a FIFO and pairs the open() to know exactly
                   when the worker is committed — no sleeps, no races.
                   Returns once unblocked.
  crash            Exit with code 1 (simulates a crashed backend).
  sandbox          Kill self with SIGSYS so `Popen.poll()` returns -31
                   (the sandbox-escape path).
  error            Return {"error": "mock error message"}.
  many <n>         Return <n> hits in total, paged like the real backend:
                   at most `max_results` (default MOCK_PAGE_SIZE, else 200)
                   per request, starting at the request's `offset`, with
                   the backend's header lines.
  flags            Return a private and a deprecated hit.
  <anything else>  Return a sample result with one hit. Its header echoes
                   the query, whether theorems are excluded, and the other
                   search settings of the request, so tests can check what
                   the server forwards.

Env vars:
  MOCK_NO_GREETING=1       Send a wrong greeting line, to exercise the
                           greeting-failure path in Loogle.start().
  MOCK_FAIL_GREETING_IF=<path>
                           Send a wrong greeting iff <path> exists at
                           startup. Lets a test arm the next subprocess
                           invocation to fail without affecting the
                           first one — useful for exercising the
                           "restart itself failed" branch.
  MOCK_PAGE_SIZE=<n>       Page size for `many <n>`, standing in for the
                           backend's --max-results.
  MOCK_HANG_BEFORE_GREETING=1
                           Block forever before printing the greeting,
                           so the test can exercise the startup-timeout
                           path in Loogle._read_greeting.
"""
import sys
import os
import json
import signal
import time


KINDS = ["theorem", "instance", "class", "type", "definition"]
LIBRARIES = ["core", "lean", "batteries", "mathlib", "other"]


def check_ids(request, field, known):
    """Rejects unknown ids like the real binary does, so a server sending a wrong id fails
    the tests instead of being silently ignored."""
    for i in request.get(field, []):
        if i not in known:
            return f"Invalid request: unknown id \"{i}\" in field \"{field}\""
    return None


def handle(request):
    query = request["query"]
    offset = request.get("offset", 0)
    error = check_ids(request, "exclude_kinds", KINDS) \
        or check_ids(request, "exclude_libraries", LIBRARIES)
    if error:
        return {"error": error}
    # As in the real binary: `exclude_theorems` adds or removes "theorem" from the kinds.
    kinds = set(request.get("exclude_kinds", []))
    if "exclude_theorems" in request:
        if request["exclude_theorems"]:
            kinds.add("theorem")
        else:
            kinds.discard("theorem")
    exclude_theorems = "theorem" in kinds
    settings = {k: v for k, v in request.items() if k not in ("query", "offset")}
    if query == "crash":
        sys.exit(1)
    if query == "sandbox":
        os.kill(os.getpid(), signal.SIGSYS)  # signal 31 on Linux -> poll() == -31
        sys.exit(1)  # in case the signal is queued
    if query == "error":
        return {"error": "mock error message"}
    if query.startswith("many "):
        n = int(query[len("many "):])
        size = request.get("max_results", int(os.environ.get("MOCK_PAGE_SIZE", "200")))
        page = range(offset, min(n, offset + size))
        header = f"Found {n} declarations mentioning Mock (offset={offset}).\n"
        if offset == 0:
            if n > size:
                header += f"Of these, only the first {size} are shown.\n"
        elif offset < n:
            header += f"Of these, {offset + 1} to {page[-1] + 1} are shown.\n"
        else:
            header += f"Of these, none are shown (offset {offset}).\n"
        return {
            "header": header,
            "count": n,
            "hits": [{"name": f"Mock.hit{i}", "module": "Mock.Example",
                      "type": "Nat"} for i in page],
            "heartbeats": 1,
        }
    if query.startswith("block "):
        path = query[len("block "):]
        # open() on a FIFO blocks until a writer attaches; the subsequent
        # read() blocks until the writer sends a byte. Both halves give
        # the test a deterministic synchronization point with no sleeps.
        with open(path, "r") as f:
            f.read(1)
        return {"header": f"unblocked {path}", "count": 0, "hits": [], "heartbeats": 0}
    if query == "flags":
        return {
            "header": "Found 2 declarations whose name contains \"flags\".\n",
            "count": 2,
            "hits": [
                {"name": "Mock.privateHit", "module": "Mock.Example", "type": "Nat",
                 "private": True},
                {"name": "Mock.deprecatedHit", "module": "Mock.Example", "type": "Nat",
                 "deprecated": True},
            ],
            "heartbeats": 1,
        }
    return {
        "header": f"Mock results for: {query} (exclude_theorems={exclude_theorems}) "
                  f"(settings={json.dumps(settings, sort_keys=True)})",
        "count": 1,
        "hits": [{
            "name": "Mock.example",
            "module": "Mock.Example",
            "type": "Nat → Nat",
        }],
        "heartbeats": 1,
    }


def main():
    if os.environ.get("MOCK_HANG_BEFORE_GREETING"):
        # Sleep well past any reasonable startup-timeout. The server
        # will kill us when its timeout fires.
        time.sleep(86400)
    fail_if = os.environ.get("MOCK_FAIL_GREETING_IF")
    bad = bool(os.environ.get("MOCK_NO_GREETING")) \
        or (fail_if is not None and os.path.exists(fail_if))
    if bad:
        sys.stdout.write("not a greeting\n")
    else:
        sys.stdout.write("Loogle is ready.\n")
    sys.stdout.flush()

    for line in sys.stdin:
        request = json.loads(line)
        result = handle(request)
        sys.stdout.write(json.dumps(result) + "\n")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
