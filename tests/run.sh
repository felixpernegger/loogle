#!/usr/bin/env bash
# End-to-end tests for the loogle binary. Requires that the loogle binary has
# already been built in the parent project's .lake tree (e.g. via `lake build`
# at the repo root).
set -euo pipefail

cd "$(dirname "$0")"
TESTS_DIR=$(pwd)
ROOT=$(cd .. && pwd)
LOOGLE_BIN="$ROOT/.lake/build/bin/loogle"

if [ ! -x "$LOOGLE_BIN" ]; then
  echo "loogle binary not found at $LOOGLE_BIN" >&2
  echo "Build it first: lake build" >&2
  exit 1
fi

failures=0
TMP_IDX=$(mktemp -d)/loogle.idx

# Build the test sub-project (MyMod.olean), or bring it up to date.
ensure_built () {
  local proj="$1"
  echo "Building $proj..."
  ( cd "$proj" && lake build >/dev/null )
}

cleanup () {
  rm -f "$TMP_IDX"
  rmdir "$(dirname "$TMP_IDX")" 2>/dev/null || true
  # Restore mutated MyMod.lean
  if [ -f "$TESTS_DIR/lake-env/MyMod.lean.bak" ]; then
    mv "$TESTS_DIR/lake-env/MyMod.lean.bak" "$TESTS_DIR/lake-env/MyMod.lean"
    ( cd "$TESTS_DIR/lake-env" && lake build >/dev/null 2>&1 ) || true
  fi
  # Make sure we don't leave the build dir read-only
  chmod u+w "$TESTS_DIR/lake-env/.lake/build/lib/lean" 2>/dev/null || true
  # Drop any default-location index file we created
  rm -f "$TESTS_DIR/lake-env/.lake/build/lib/lean/MyMod.loogle-index"
  rm -f "$TESTS_DIR/lake-exe/.lake/build/lib/lean/MyMod.loogle-index"
}
trap cleanup EXIT

# Run a command, expect zero exit, diff combined stdout+stderr against $expected.
run_scenario () {
  local name="$1"
  local expected="$2"
  shift 2
  echo "=== Scenario: $name ==="
  echo "+ $*"
  local actual
  if ! actual=$("$@" 2>&1); then
    echo "Command exited non-zero" >&2
    echo "$actual" >&2
    failures=$((failures + 1))
    return
  fi
  if ! diff -u <(printf '%s\n' "$expected") <(printf '%s\n' "$actual"); then
    echo "Output mismatch in scenario $name" >&2
    failures=$((failures + 1))
  fi
}

# Run a command, expect zero exit. Diff stdout against $expected_stdout.
# Assert that $stderr_needle appears in stderr (use empty string to skip).
run_scenario_split () {
  local name="$1"
  local expected_stdout="$2"
  local stderr_needle="$3"
  shift 3
  echo "=== Scenario: $name ==="
  echo "+ $*"
  local err_file
  err_file=$(mktemp)
  local out
  if ! out=$("$@" 2>"$err_file"); then
    echo "Command exited non-zero" >&2
    cat "$err_file" >&2
    rm -f "$err_file"
    failures=$((failures + 1))
    return
  fi
  if ! diff -u <(printf '%s\n' "$expected_stdout") <(printf '%s\n' "$out"); then
    echo "Stdout mismatch in scenario $name" >&2
    failures=$((failures + 1))
  fi
  if [ -n "$stderr_needle" ] && ! grep -qF -- "$stderr_needle" "$err_file"; then
    echo "Stderr in scenario $name does not contain '$stderr_needle':" >&2
    cat "$err_file" >&2
    failures=$((failures + 1))
  fi
  # If we expect no stderr noise, complain if there is some.
  if [ -z "$stderr_needle" ] && [ -s "$err_file" ]; then
    echo "Stderr in scenario $name should be empty but contains:" >&2
    cat "$err_file" >&2
    failures=$((failures + 1))
  fi
  rm -f "$err_file"
}

# Run a command, expect non-zero exit and $needle in stderr.
run_scenario_fail () {
  local name="$1"
  local needle="$2"
  shift 2
  echo "=== Scenario: $name (expect failure) ==="
  echo "+ $*"
  local err_file
  err_file=$(mktemp)
  if "$@" >/dev/null 2>"$err_file"; then
    echo "Scenario $name: expected non-zero exit but got 0" >&2
    cat "$err_file" >&2
    rm -f "$err_file"
    failures=$((failures + 1))
    return
  fi
  if ! grep -qF -- "$needle" "$err_file"; then
    echo "Scenario $name: stderr did not contain '$needle':" >&2
    cat "$err_file" >&2
    failures=$((failures + 1))
  fi
  rm -f "$err_file"
}

EXPECTED='Found 2 declarations mentioning myUniqueValue.

myUniqueValue (from MyMod)
myUniqueValue_eq (from MyMod)'

# ---------------------------------------------------------------------------
# Baseline: loogle runs in both `lake exe` and `lake env` invocation patterns.
# ---------------------------------------------------------------------------

ensure_built lake-exe
run_scenario "lake-exe" "$EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-exe && lake exe loogle --index-mode none --module MyMod 'myUniqueValue'"

ensure_built lake-env
run_scenario "lake-env" "$EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod 'myUniqueValue'"

# Cover each shape of `#find` filter end-to-end — including the
# suggestion-rendering path — through the binary.

# Turnstile + term equation (the case originally reported broken).
TURNSTILE_EXPECTED='Found one declaration mentioning Nat, myUniqueValue, and Eq.
Of these, one matches your pattern(s).

myUniqueValue_eq (from MyMod)'
run_scenario "lake-env turnstile query" "$TURNSTILE_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod '|- myUniqueValue = _'"

# String-literal filter (matches by name fragment).
STR_EXPECTED='Found 2 declarations whose name contains "myUnique".

myUniqueValue (from MyMod)
myUniqueValue_eq (from MyMod)'
run_scenario "lake-env string-literal filter" "$STR_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod '\"myUnique\"'"

# Multiple comma-separated filters.
MULTI_EXPECTED='Found 2 declarations mentioning myUniqueValue.
Of these, one has a name containing "eq".

myUniqueValue_eq (from MyMod)'
run_scenario "lake-env comma-separated filters" "$MULTI_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod 'myUniqueValue, \"eq\"'"

# Suggestion path — bare unknown identifier produces both a name-fragment
# suggestion and a qualified-name suggestion. Renders ident and string
# filters.
SUGG_BARE_EXPECTED='unknown identifier '\''aUniqueNSValue'\''
Maybe you meant:
* "aUniqueNSValue"
* MyNS.aUniqueNSValue'
run_scenario "lake-env suggestion path (bare ident)" "$SUGG_BARE_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod 'aUniqueNSValue'"

# Suggestion path — turnstile + equation with an unknown ident. The
# rendered suggestion preserves the user's turnstile spelling.
SUGG_TURN_EXPECTED='Unknown identifier `aUniqueNSValue`
Maybe you meant:
* |- MyNS.aUniqueNSValue = _'
run_scenario "lake-env suggestion path (turnstile + equation)" "$SUGG_TURN_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod '|- aUniqueNSValue = _'"

# Unicode turnstile — should behave identically to the ASCII `|-` form.
run_scenario "lake-env unicode turnstile" "$TURNSTILE_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod '⊢ myUniqueValue = _'"

# A bare general term (not just an ident / str / turnstile) — exercises
# the catch-all `$s:term` arm in `find`.
run_scenario "lake-env general term filter" "$TURNSTILE_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod 'myUniqueValue = _'"

# `_` on its own should give a helpful error, not a crash.
UNDERSCORE_EXPECTED='Cannot search for _. Did you forget to put a term pattern in parentheses?'
run_scenario "lake-env underscore-only filter" "$UNDERSCORE_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod '_'"

# A keyword such as `repeat` does not parse as a term; it is searched for as
# the name `«repeat»` instead, with a note, so the usual suggestions appear
# (nomeata/loogle#15). Also as one of several filters, and with a comma in a
# string literal, which must not be taken for a filter separator.
KW_EXPECTED='`repeat` is a Lean keyword, so it was searched for as the name `«repeat»`.
unknown identifier '\''repeat'\''
Maybe you meant:
* "repeat"
* Nat.repeat'
run_scenario "lake-env keyword query" "$KW_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod 'repeat'"
KW_MULTI_EXPECTED='`def` is a Lean keyword, so it was searched for as the name `«def»`.
unknown identifier '\''def'\''
Maybe you meant:
* myUniqueValue, "def"'
run_scenario "lake-env keyword among filters" "$KW_MULTI_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod 'myUniqueValue, def'"
KW_STR_EXPECTED='`at` and `if` are Lean keywords, so they were searched for as the names `«at»` and `«if»`.
unknown identifier '\''at'\''
Maybe you meant:
* "a, b", "at", «if»'
run_scenario "lake-env keywords next to a string with a comma" "$KW_STR_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod '\"a, b\", at, if'"

# Multiple filters where one is a turnstile pattern.
MIXED_EXPECTED='Found one declaration mentioning myUniqueValue and Eq.
Of these, one matches your pattern(s).

myUniqueValue_eq (from MyMod)'
run_scenario "lake-env mixed ident + turnstile filters" "$MIXED_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod 'myUniqueValue, |- _ = _'"

# --exclude-theorems drops the theorem `myUniqueValue_eq`.
EXCL_EXPECTED='Found 2 declarations mentioning myUniqueValue.
Of these, one is not a theorem.

myUniqueValue (from MyMod)'
run_scenario "lake-env --exclude-theorems" "$EXCL_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod --exclude-theorems 'myUniqueValue'"

# When excluding theorems leaves no hit for a pattern, the "search by names
# only" suggestion is still offered if that search has non-theorem hits.
SUGG_EXCL_EXPECTED="['myUniqueValue']"
run_scenario "lake-env --exclude-theorems keeps useful suggestion" "$SUGG_EXCL_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod --json --exclude-theorems 'myUniqueValue, \"zzz\"' \
    | python3 -c 'import json, sys; print(json.load(sys.stdin).get(\"suggestions\"))'"

# Search settings. Deprecated and private declarations are left out unless asked for
# (`MyMod` has a private `myUniquePrivate` and a deprecated `myOldValue`); other libraries
# can be left out.
PRIV_EXPECTED='Found 3 declarations mentioning myUniqueValue.

myUniqueValue (from MyMod)
myUniquePrivate (from MyMod) [private]
myUniqueValue_eq (from MyMod)'
run_scenario "lake-env --include-private" "$PRIV_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod --include-private 'myUniqueValue'"
# A private declaration is listed under the name it was declared with.
PRIV_JSON_EXPECTED="[('myUniquePrivate', True)]"
run_scenario "lake-env --include-private (json)" "$PRIV_JSON_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod --json --include-private '\"myUniquePrivate\"' \
    | python3 -c 'import json, sys; print([(h[\"name\"], h.get(\"private\")) for h in json.load(sys.stdin)[\"hits\"]])'"
# When nothing is left, the header says what including them would find.
PRIV_HINT_EXPECTED='Found 0 declarations whose name contains "myUniquePrivate".
Including private declarations would find one.'
run_scenario "lake-env private declaration hint" "$PRIV_HINT_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod '\"myUniquePrivate\"'"
DEPR_HINT_EXPECTED='Found one declaration whose name contains "myOldValue".
Of these, 0 are not deprecated.
Including deprecated declarations would find one.'
run_scenario "lake-env deprecated declaration hint" "$DEPR_HINT_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod '\"myOldValue\"'"
DEPR_EXPECTED='Found one declaration whose name contains "myOldValue".

myOldValue (from MyMod) [deprecated]'
run_scenario "lake-env --include-deprecated" "$DEPR_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod --include-deprecated '\"myOldValue\"'"
LIBS_EXPECTED='Found 2 declarations mentioning myUniqueValue.
Of these, 0 are not from other libraries.'
run_scenario "lake-env --exclude-libraries" "$LIBS_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod --exclude-libraries other 'myUniqueValue'"
run_scenario_fail "lake-env --exclude-kinds with an unknown kind" \
  "invalid argument for --exclude-kinds; expected a comma-separated list of theorem, instance, class, type, definition" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode none --module MyMod --exclude-kinds lemma 'myUniqueValue'"

# --json-requests: per-query options in interactive mode (as used by
# server.py). Each request line, malformed ones included, gets exactly one
# answer; an omitted `exclude_theorems` falls back to the CLI default.
JSONREQ_EXPECTED='Loogle is ready.
Found 2 declarations mentioning myUniqueValue.

myUniqueValue (from MyMod)
myUniqueValue_eq (from MyMod)
Found 2 declarations mentioning myUniqueValue.
Of these, one is not a theorem.

myUniqueValue (from MyMod)
Invalid request: expected a JSON object with a string field "query"
Found 2 declarations mentioning myUniqueValue.
Of these, one is not a theorem.

myUniqueValue (from MyMod)'
run_scenario "lake-env --interactive --json-requests" "$JSONREQ_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && printf '%s\\n' \
    '{\"query\": \"myUniqueValue\", \"exclude_theorems\": false}' \
    '{\"query\": \"myUniqueValue\", \"exclude_theorems\": true}' \
    '{\"exclude_theorems\": true}' \
    '{\"query\": \"myUniqueValue\"}' \
  | lake env '$LOOGLE_BIN' --index-mode none --module MyMod --exclude-theorems --interactive --json-requests"

# The search settings of --json-requests. `exclude_theorems` adds to (or removes from)
# `exclude_kinds`; unknown kinds and libraries are rejected.
SETTINGS_EXPECTED='Loogle is ready.
Found 2 declarations mentioning myUniqueValue.
Of these, one is not a definition.

myUniqueValue_eq (from MyMod)
Found 2 declarations mentioning myUniqueValue.
Of these, 0 are not theorems or definitions.

Found 3 declarations mentioning myUniqueValue.
Of these, 3 are not from Batteries or Mathlib.
Of these, only the first 1 are shown.

myUniqueValue (from MyMod)
Invalid request: unknown kind "lemma" in field "exclude_kinds"
Invalid request: unknown library "std" in field "exclude_libraries"
Invalid request: field "include_private" must be a boolean'
run_scenario "lake-env --json-requests settings" "$SETTINGS_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && printf '%s\\n' \
    '{\"query\": \"myUniqueValue\", \"exclude_kinds\": [\"definition\"]}' \
    '{\"query\": \"myUniqueValue\", \"exclude_kinds\": [\"definition\"], \"exclude_theorems\": true}' \
    '{\"query\": \"myUniqueValue\", \"exclude_libraries\": [\"mathlib\", \"batteries\"], \"include_private\": true, \"max_results\": 1}' \
    '{\"query\": \"myUniqueValue\", \"exclude_kinds\": [\"lemma\"]}' \
    '{\"query\": \"myUniqueValue\", \"exclude_libraries\": [\"std\"]}' \
    '{\"query\": \"myUniqueValue\", \"include_private\": \"yes\"}' \
  | lake env '$LOOGLE_BIN' --index-mode none --module MyMod --interactive --json-requests"

# Paging with `offset` (the web UI's "Show more"), here with pages of one hit.
# A malformed offset is rejected; one past the end gives an empty page.
PAGING_EXPECTED='Loogle is ready.
Found 2 declarations mentioning myUniqueValue.
Of these, only the first 1 are shown.

myUniqueValue (from MyMod)
Found 2 declarations mentioning myUniqueValue.
Of these, 2 to 2 are shown.

myUniqueValue_eq (from MyMod)
Found 2 declarations mentioning myUniqueValue.
Of these, none are shown (offset 2).

Invalid request: field "offset" must be a natural number'
run_scenario "lake-env --json-requests paging" "$PAGING_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && printf '%s\\n' \
    '{\"query\": \"myUniqueValue\"}' \
    '{\"query\": \"myUniqueValue\", \"offset\": 1}' \
    '{\"query\": \"myUniqueValue\", \"offset\": 2}' \
    '{\"query\": \"myUniqueValue\", \"offset\": -1}' \
  | lake env '$LOOGLE_BIN' --index-mode none --module MyMod --max-results 1 --interactive --json-requests"

# A page past the end is empty, but must not suggest a names-only search:
# the query did have hits.
PAGE_SUGG_EXPECTED='2 [] None'
run_scenario "lake-env paging past the end has no suggestion" "$PAGE_SUGG_EXPECTED" \
  bash -c "cd $TESTS_DIR/lake-env && echo '{\"query\": \"myUniqueValue\", \"offset\": 5}' \
    | lake env '$LOOGLE_BIN' --index-mode none --module MyMod --json --interactive --json-requests \
    | tail -n 1 | python3 -c 'import json, sys; d = json.load(sys.stdin); print(d[\"count\"], d[\"hits\"], d.get(\"suggestions\"))'"

# ---------------------------------------------------------------------------
# Index lifecycle scenarios — all in the lake-env project for simplicity.
# ---------------------------------------------------------------------------

DEFAULT_IDX="$TESTS_DIR/lake-env/.lake/build/lib/lean/MyMod.loogle-index"
rm -f "$DEFAULT_IDX" "$TMP_IDX"

# --use-index, first call: builds, writes to default path, warns on stderr.
run_scenario_split "use-index initial build (default path)" \
  "$EXPECTED" "rebuilding" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode use --module MyMod 'myUniqueValue'"
[ -f "$DEFAULT_IDX" ] || {
  echo "Expected $DEFAULT_IDX to exist after first --use-index call" >&2
  failures=$((failures + 1))
}

# --use-index, second call: reads the file silently.
run_scenario_split "use-index reuse (default path)" \
  "$EXPECTED" "" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode use --module MyMod 'myUniqueValue'"

# --read-index on a fresh index: succeeds silently.
run_scenario_split "read-index on fresh index" \
  "$EXPECTED" "" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode read --module MyMod 'myUniqueValue'"

# The index file has the private declarations too.
run_scenario_split "read-index finds private declarations" \
  "$PRIV_EXPECTED" "" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode read --module MyMod --include-private 'myUniqueValue'"

# An index of another format (same depHash, other `indexFormatVersion`) is stale too.
# The version is overwritten in a copy of the file, keeping its length.
OLD_FORMAT_IDX="$(dirname "$TMP_IDX")/old-format.idx"
perl -pe 's/\(index format (\d+)\)/"(index format " . ("x" x length($1)) . ")"/e' \
  "$DEFAULT_IDX" > "$OLD_FORMAT_IDX"
run_scenario_fail "read-index on an index of another format" \
  "is stale" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode read --index-file '$OLD_FORMAT_IDX' --module MyMod 'myUniqueValue'"
rm -f "$OLD_FORMAT_IDX"

# --index-file override puts the file at a custom path.
rm -f "$TMP_IDX"
run_scenario_split "use-index with --index-file override" \
  "$EXPECTED" "rebuilding" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode use --index-file '$TMP_IDX' --module MyMod 'myUniqueValue'"
[ -f "$TMP_IDX" ] || {
  echo "Expected $TMP_IDX to exist after --index-file override" >&2
  failures=$((failures + 1))
}

# --read-index on a missing file: fails non-zero with a helpful message.
run_scenario_fail "read-index on missing file" \
  "no index file at /this/path/does/not/exist.idx" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode read --index-file '/this/path/does/not/exist.idx' --module MyMod 'myUniqueValue'"

# Mutate MyMod.lean so the .trace depHash changes; rebuild the olean.
cp "$TESTS_DIR/lake-env/MyMod.lean" "$TESTS_DIR/lake-env/MyMod.lean.bak"
echo "def loogleTestExtraDef : Nat := 1" >> "$TESTS_DIR/lake-env/MyMod.lean"
( cd "$TESTS_DIR/lake-env" && lake build >/dev/null )

# --read-index on the now-stale default index: fails with "is stale".
run_scenario_fail "read-index on stale index" \
  "is stale" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode read --module MyMod 'myUniqueValue'"

# --use-index on the same stale index: warns and rebuilds, then succeeds.
run_scenario_split "use-index on stale index (rebuilds)" \
  "$EXPECTED" "is stale" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode use --module MyMod 'myUniqueValue'"

# After the rebuild, --read-index should succeed silently again.
run_scenario_split "read-index after use-index rebuilt" \
  "$EXPECTED" "" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode read --module MyMod 'myUniqueValue'"

# Restore MyMod.lean (also rebuild) — done via the EXIT trap.

# --write-index against a read-only default location: error message must
# suggest --index-file.
chmod a-w "$TESTS_DIR/lake-env/.lake/build/lib/lean"
run_scenario_fail "write-index to read-only default location" \
  "--index-file" \
  bash -c "cd $TESTS_DIR/lake-env && lake env '$LOOGLE_BIN' --index-mode write --module MyMod 'myUniqueValue'"
chmod u+w "$TESTS_DIR/lake-env/.lake/build/lib/lean"

# A module without a Lake trace file (here: `Init`, which ships with the
# toolchain). The default `use` mode should warn and fall back to an
# in-memory build; `read` mode should fail with a clear error.
# (`Nat.ctor_eq_zero` is deprecated, hence the "not deprecated" line.)
INIT_EXPECTED='Found 5 declarations mentioning Nat.zero.
Of these, 4 are not deprecated.

Nat.zero (from Init.Prelude)
Nat.zero_eq (from Init.Data.Nat.Basic)
Nat.recCompiled (from Init.Data.Nat.Basic)
Nat.rec_eq_recCompiled (from Init.Data.Nat.Basic)'
run_scenario_split "no-trace module under default (use) mode" \
  "$INIT_EXPECTED" "no Lake trace file for Init" \
  "$LOOGLE_BIN" --module Init 'Nat.zero'
INIT_CORE_EXPECTED='Found 5 declarations mentioning Nat.zero.
Of these, 0 are not from Init/Std.'
run_scenario_split "--exclude-libraries core" \
  "$INIT_CORE_EXPECTED" "no Lake trace file for Init" \
  "$LOOGLE_BIN" --module Init --exclude-libraries core 'Nat.zero'
run_scenario_fail "no-trace module under --index-mode read" \
  "no Lake trace file for Init" \
  "$LOOGLE_BIN" --module Init --index-mode read 'Nat.zero'

# ---------------------------------------------------------------------------
if [ "$failures" -gt 0 ]; then
  echo "FAILED: $failures scenario(s)" >&2
  exit 1
fi
echo "All scenarios passed."
