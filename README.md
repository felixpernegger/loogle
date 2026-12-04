Loogle+
=======

Loogle+ is a modified fork of [Loogle](https://github.com/nomeata/loogle), a
search tool for [Lean]/[Mathlib] created by Joachim Breitner. Loogle can be used
on the web, via a zulip bot, via APIs, from VSCode or nvim extensions as a Lean
command or a command line tool. The original runs at
<https://loogle.lean-lang.org/>.

Loogle+ is not affiliated with or endorsed by the Loogle project. It keeps
Loogle's code, file names and command-line interface, and adds:

* search settings in the web UI: exclude theorems, restrict results to kinds of
  declarations (definitions, structures, instances, …) and to libraries, and
  optionally include deprecated and private declarations;
* "Show more" paging of results in the web UI;
* an OpenSearch descriptor, so browsers can add it as a search engine;
* searching for keywords such as `repeat` as names;
* "Maybe you meant" suggestions for names that differ only in capitalisation;
* a fix for error messages that failed with "invalid MessageData.lazy".

The full list of changes is the git history on top of
[`nomeata/loogle`](https://github.com/nomeata/loogle). See
[License](#license) for how the original work is credited.

    $ loogle '(List.replicate (_ + _) _ = _)'
    Found 5 declarations mentioning List.replicate, HAdd.hAdd and Eq.
    Of these, 3 match your patterns.

    List.replicate_add
    List.replicate_succ
    List.replicate_succ'

[lean]: https://leanprover.github.io/
[mathlib]: https://github.com/leanprover-community/mathlib4

Running locally
---------------

The loogle binary searches any Lake project of the same Lean toolchain — your
project does **not** need to depend on loogle. The setup is:

1. Clone this repository and `cd` into it.
2. Copy the target project's `lean-toolchain` into this checkout, so the
   loogle binary is built with the same toolchain as the oleans it will
   read:

       cp /path/to/project/lean-toolchain .

3. Run `lake build`. This produces the binary at `.lake/build/bin/loogle`.
4. From the target project, point loogle at the module you want to search:

       lake env /path/to/loogle/.lake/build/bin/loogle \
         --module MyModule "<query>"

   The first call builds the search index (slow); by default loogle caches
   it on disk next to the module's `.olean` so subsequent calls are fast,
   and quietly rebuilds it whenever the underlying `.olean`s change, or when
   a new version of loogle indexes differently. If the default location is
   not writable, pass `--index-file PATH` to choose another, or
   `--index-mode none` to skip the cache entirely.

   A deployment that starts loogle with `--index-mode read` must rebuild
   the index after updating loogle (`--index-mode write`), since an index
   written by an older version counts as stale. Doing that once before
   starting the workers also saves each of them from rebuilding it.

CLI Usage
---------

    USAGE:
      loogle [OPTIONS] [QUERY]

    OPTIONS:
      --help
      --interactive, -i     read querys from stdin
      --json, -j            print result in JSON format
      --module mod          import this module (default: Mathlib)
      --path path           search for .olean files here (default: the build time path)
      --index-mode MODE     how to manage the on-disk search index. One of:
                              use   (default) load if present and up-to-date,
                                    otherwise build and write
                              read  load existing index; refuse to start if it
                                    is missing or out of date
                              write always (re)build the index and write it
                              none  build in memory and discard on exit
      --index-file PATH     override the default index path. The default lives
                            next to the root module's .olean (with .loogle-index
                            extension); pass this if that location is read-only.
      --max-results n       limit the number of returned hits (default: 200)
      --exclude-theorems    omit theorems and lemmas from the results
      --exclude-kinds k,..  omit these kinds of declarations: theorem, instance,
                            class, type, definition
      --exclude-libraries l,..
                            omit declarations from these libraries: core (Init,
                            Std), lean (Lean, Lake), batteries, mathlib, other
      --include-deprecated  include deprecated declarations
      --include-private     include private declarations
      --json-requests       with --interactive: read each query as a JSON object
                            {"query": "...", "exclude_theorems": true,
                             "exclude_kinds": ["instance"],
                             "exclude_libraries": ["lean"],
                             "include_deprecated": true,
                             "include_private": true,
                             "max_results": 50, "offset": 200},
                            where all fields but "query" are optional and
                            override the options above; "offset" skips that
                            many hits (for paging)

Every declaration has exactly one kind, the first of these that applies:

* a *theorem* is a declaration whose type is a proposition. That covers
  everything declared with `theorem` or `lemma`, but also `Prop`-valued
  instances, axioms and structure fields, constructors of inductive
  propositions, and `def`s of proposition type;
* an *instance* (that carries data);
* a *class*;
* a *type*: a declaration whose type is `Type u` or a function type ending in
  it, so a structure or inductive type, but also e.g. `def Matrix`; `Prop`-valued
  predicates do not count;
* a *definition*: everything else, e.g. functions, constructors, structure
  fields and predicates.

Deprecated declarations are left out unless `--include-deprecated` is given.
Private declarations are left out unless `--include-private` is given; only
those written by people are found, not auto-generated ones, and they are
listed under the name they were declared with. If they are the only
declarations that match, the result says how many would be found by including
them.

In Lean, `#find` honours the corresponding options `find.excludeTheorems`,
`find.excludeKinds`, `find.excludeLibraries` (comma-separated lists as strings),
`find.includeDeprecated` and `find.includePrivate`.

Web service
-----------

This tool is the backend of <https://loogle.lean-lang.org/>. This is currently
running on a virtual host with a nixos system with a nginx reverse proxy (for
SSL) in front of a small python HTTP server (see `./server.py`) that uses
`loogle`. It automatically tries to upgrade to the latest mathlib every 6
hours.

You can run this server locally as well. The wrapper has to run from the
loogle checkout (it opens `blurb.html`, `loogle.png`, … from the current
directory), and pass the directory of the project you want to search via
`--project-dir`:

    lake build
    ./server.py --project-dir /path/to/project -- --module RootModule

The wrapper accepts `--host`, `--port`, `--loogle-bin`, and `--project-dir`,
and forwards any arguments after `--` to the loogle binary.

At the path `/json?q=…` (instead of `/?q=…`), the result is returned in JSON
format. No stability of the format is guaranteed at this point. Both paths
take the search settings of the web page's "Advanced settings" as URL
parameters:

* `&exclude_theorems=on` omits theorems and lemmas;
* `&exclude_kinds=instance,class` omits these kinds of declarations
  (`theorem`, `instance`, `class`, `type`, `definition`);
* `&exclude_libraries=lean,mathlib` omits declarations from these libraries
  (`core` for `Init` and `Std`, `lean` for `Lean` and `Lake`, `batteries`,
  `mathlib`, `other`);
* `&include_deprecated=on` and `&include_private=on` include deprecated and
  private declarations;
* `&per_page=50` sets the number of hits per page (at most 500).

In the JSON result, private and deprecated hits carry `"private": true` and
`"deprecated": true`.

Zulip bot
---------

The [leanprover Zulip chat](https://leanprover.zulipchat.com/) has a bot called
`loogle` that will respond to messages with the first two hits from loogle.
Just write `@**loogle** query` in a public stream.

It is implemented via an outgoing webhook to the above web service.

Editor integration
------------------

These are created by their respective maintainers; reach out to them if you have questions

* [VS Code extension “Loogle Lean”](https://marketplace.visualstudio.com/items?itemName=ShreyasSrinivas.loogle-lean)
* [`lean.nvim`](https://github.com/Julian/lean.nvim#features) has built-in support for loogle.

Declaration filtering
---------------------

Auto-generated declarations (e.g. `injEq`, `sizeOf_spec`, `casesOn`) are hidden
from search results. The filtering logic follows doc-gen4's `isBlackListed`
(see `Loogle/BlackListed.lean`).

Contact
-------

Loogle was created by Joachim Breitner <<mail@joachim-breitner.de>>. Report
problems with Loogle+'s own changes in this fork; report problems with Loogle
itself at <https://github.com/nomeata/loogle>.

License
-------

Loogle+ is distributed under the Apache License 2.0, like Loogle; see
[`LICENSE`](LICENSE). It is a derivative work of Loogle, and the copyright
notices in the source files are those of the original authors and are kept
unchanged. Files changed in this fork are recorded as changed in its git
history: every commit on top of `nomeata/loogle` is a modification made for
Loogle+. The name "Loogle" belongs to the original project and is used here
only to say where Loogle+ comes from.
