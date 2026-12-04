#!/usr/bin/env python3

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import argparse
import urllib
import subprocess
import json
import html
import sys
import time
import re
import os
import queue
import threading


def parse_args():
    parser = argparse.ArgumentParser(
        description="Loogle HTTP frontend. Any arguments after `--` are "
                    "forwarded to the loogle subprocess, appended after the "
                    "always-passed `--json --interactive --json-requests` (e.g. "
                    "`-- --module Init.Data.List.Basic --max-results 50`).",
        allow_abbrev=False,
    )
    parser.add_argument("--host", default="localhost",
                        help="HTTP listen address (default: localhost)")
    parser.add_argument("--port", type=int, default=8088,
                        help="HTTP listen port (default: 8088)")
    parser.add_argument("--loogle-bin", default=".lake/build/bin/loogle",
                        help="Path to the loogle binary (default: "
                             ".lake/build/bin/loogle)")
    parser.add_argument("--restart-delay", type=float, default=5.0,
                        help="Seconds to wait for a misbehaving worker to "
                             "die before polling its exit code (default: "
                             "5.0). Lower values make the test suite quick.")
    parser.add_argument("--startup-timeout", type=float, default=600.0,
                        help="Seconds to wait for a worker subprocess to "
                             "print its greeting before giving up on the "
                             "startup attempt (default: 600). Caps the "
                             "blast radius of a wedged backend on restart.")
    parser.add_argument("--workers", type=int, default=1,
                        help="Number of loogle worker subprocesses (default: "
                             "1). Each worker holds its own mathlib in RAM. "
                             "Requests that arrive when all workers are busy "
                             "receive HTTP 503.")
    parser.add_argument("--project-dir", default=None,
                        help="Lake project directory to serve. When set, the "
                             "loogle subprocess is invoked via `lake -d <dir> "
                             "env <loogle-bin> ...` so it sees the project's "
                             "LEAN_PATH, and the project's name + git "
                             "revision are shown in the page footer.")
    parser.add_argument("--public-url", default=None,
                        help="Public base URL of this instance (e.g. "
                             "https://loogle.lean-lang.org), used in the "
                             "OpenSearch description at /opensearch.xml. "
                             "Default: derived from the request's Host and "
                             "X-Forwarded-Proto headers.")
    return parser.parse_known_args()


args, loogle_extra_args = parse_args()
if args.workers < 1:
    sys.exit(f"--workers must be at least 1 (got {args.workers})")
if args.restart_delay < 0:
    sys.exit(f"--restart-delay must be non-negative (got {args.restart_delay})")
if args.startup_timeout <= 0:
    sys.exit(f"--startup-timeout must be positive (got {args.startup_timeout})")
hostName = args.host
serverPort = args.port
loogleBin = args.loogle_bin
restartDelay = args.restart_delay
startupTimeout = args.startup_timeout
projectDir = args.project_dir
publicUrl = args.public_url.rstrip("/") if args.public_url else None
# Strip a leading "--" separator if the user used one to delimit forwarded args.
if loogle_extra_args and loogle_extra_args[0] == "--":
    loogle_extra_args = loogle_extra_args[1:]

blurb = open("./blurb.html","rb").read()
icon = open("./loogle.png","rb").read()
banner = open("./loogle-banner.png","rb").read()

rev1 = "UNKNOWN"
try:
    rev1 = subprocess.check_output(['git', 'rev-parse', 'HEAD']).decode('ascii').strip()
except Exception:
    pass


def find_project_info(project_dir):
    """Read the package name from `<project_dir>/lake-manifest.json` and
    the revision from `git -C <project_dir> rev-parse HEAD`. Returns a
    dict `{name, rev, github_url}` where `github_url` is the commit page
    on GitHub if the `origin` remote points at github.com, otherwise
    None. Returns None if either piece can't be determined."""
    if not project_dir:
        return None
    try:
        with open(os.path.join(project_dir, "lake-manifest.json")) as f:
            manifest = json.load(f)
    except (OSError, json.JSONDecodeError):
        return None
    name = (manifest.get("name") or "").strip("«»")
    if not name:
        return None
    try:
        rev = subprocess.check_output(
            ['git', '-C', project_dir, 'rev-parse', 'HEAD'],
            stderr=subprocess.DEVNULL,
        ).decode('ascii').strip()
    except (subprocess.CalledProcessError, OSError):
        return None
    github_url = None
    try:
        origin = subprocess.check_output(
            ['git', '-C', project_dir, 'remote', 'get-url', 'origin'],
            stderr=subprocess.DEVNULL,
        ).decode('ascii').strip()
        # Match git@github.com:owner/repo(.git) and https://github.com/owner/repo(.git)
        m = re.match(
            r'(?:git@github\.com:|https://github\.com/)([^/]+/[^/]+?)(?:\.git)?$',
            origin)
        if m:
            github_url = f"https://github.com/{m.group(1)}/commit/{rev}"
    except (subprocess.CalledProcessError, OSError):
        pass
    return {'name': name, 'rev': rev, 'github_url': github_url}


project_info = find_project_info(projectDir)

# Prometheus is optional. If the user doesn't have the `prometheus_client`
# package installed, metric updates become no-ops and the /metrics endpoint
# returns HTTP 500 with an explanatory message.
try:
    import prometheus_client
except ImportError:
    prometheus_client = None

if prometheus_client is not None:
    m_info = prometheus_client.Info('versions', 'Lean and mathlib versions')
    if project_info is not None:
        m_info.info({
            'loogle': rev1,
            'project': project_info['name'],
            'project_rev': project_info['rev'],
        })
    else:
        m_info.info({'loogle': rev1})
    m_queries = prometheus_client.Counter('queries', 'Total number of queries')
    m_errors_backend = prometheus_client.Counter('errors_backend', 'Queries failed because the backend crashed or timed out')
    m_errors_loogle = prometheus_client.Counter('errors_loogle', 'Queries where loogle itself returned an error response')
    m_errors_denylist = prometheus_client.Counter('errors_denylist', 'Requests rejected by the user-agent denylist')
    m_load_shed = prometheus_client.Counter('load_shed', 'Requests rejected because all workers were busy')
    m_restarts = prometheus_client.Counter('restarts', 'Backend worker restarts', ['reason'])
    for l in ("sandbox", "died", "unresponsive"): m_restarts.labels(l)
    m_workers_lost = prometheus_client.Counter('workers_lost', 'Workers permanently removed from the pool after a failed restart')
    m_results = prometheus_client.Histogram('results', 'Results per query', buckets=(0,1,2,5,10,50,100,200,500,1000))
    m_heartbeats = prometheus_client.Histogram('heartbeats', 'Heartbeats per query', buckets=(0,2e0,2e1,2e2,2e3,2e4))
    m_client = prometheus_client.Counter('clients', 'Clients used', ["client"])
    for l in ("web", "zulip", "json", "nvim", "vscode-lean4", "vscode-loogle", "LeanSearchClient", "lean-lsp-mcp", "meta-agent", "AutoLeanPaper"): m_client.labels(l)
else:
    class _NoopMetric:
        """Stand-in for prometheus metrics when the library is not installed.
        Every operation is a no-op; `labels(...)` returns self so chained
        calls like `m_client.labels(...).inc()` still work."""
        def inc(self, *a, **kw): pass
        def observe(self, *a, **kw): pass
        def labels(self, *a, **kw): return self
        def info(self, *a, **kw): pass
    m_info = m_queries = m_errors_backend = m_errors_loogle = m_errors_denylist = m_results = m_heartbeats = m_client = m_load_shed = m_restarts = m_workers_lost = _NoopMetric()

examples = [
    "Real.sin",
    "Real.sin, tsum",
    "Real.sin (_ + 2*Real.pi)",
    "List.replicate (_ + _) _",
    "Real.sqrt ?a * Real.sqrt ?a",
]

# Search settings, see `Find.SearchSettings` in Loogle/Find.lean. The ids are those of
# the --json-requests protocol; the order is the one shown to the user.
KINDS = [
    ("theorem", "Theorems",
     "Declarations whose type is a proposition: theorems and lemmas, but also "
     "e.g. instances of Prop-valued classes such as Nontrivial or Fact."),
    ("instance", "Instances",
     "Instances that carry data (Prop-valued instances count as theorems)."),
    ("class", "Classes", "Type classes."),
    ("type", "Types",
     "Declarations that make a type: structures and inductive types, but also defs "
     "such as Matrix or OrderDual (but not Prop-valued predicates)."),
    ("definition", "Definitions",
     "Everything else: functions, constructors, structure fields, predicates, ..."),
]
LIBRARIES = [
    ("core", "Init & Std", "Lean's core library: modules Init.* and Std.*"),
    ("lean", "Lean & Lake", "Lean's own implementation: modules Lean.* and Lake.*"),
    ("batteries", "Batteries", "Modules Batteries.*"),
    ("mathlib", "Mathlib", "Modules Mathlib.*"),
    ("other", "Other*",
     "All other libraries. For Mathlib these are the packages it imports: "
     "Aesop, Qq, ProofWidgets, Plausible, ImportGraph and LeanSearchClient."),
]
KIND_IDS = [k for k, _, _ in KINDS]
LIBRARY_IDS = [l for l, _, _ in LIBRARIES]
PAGE_SIZES = [50, 100, 200, 500]
MAX_PAGE_SIZE = 500


def backend_page_size():
    """The page size of the backend: its --max-results, if forwarded, else its default."""
    for i, arg in enumerate(loogle_extra_args):
        value = None
        if arg == "--max-results" and i + 1 < len(loogle_extra_args):
            value = loogle_extra_args[i + 1]
        elif arg.startswith("--max-results="):
            value = arg[len("--max-results="):]
        if value is not None:
            try:
                return int(value)
            except ValueError:
                pass
    return 200


default_page_size = backend_page_size()


class Settings:
    """The search settings of a request, from the URL parameters `exclude_theorems=on`,
    `exclude_kinds=a,b`, `exclude_libraries=a,b`, `include_deprecated=on`,
    `include_private=on` and `per_page=n`. Unknown ids are ignored."""

    def __init__(self, params=None):
        params = params or {}

        def flag(name):
            return params.get(name, [""])[0] in ("on", "1", "true")

        def ids(name, known, extra=()):
            given = set(extra)
            for value in params.get(name, []):
                given.update(part.strip() for part in value.split(","))
            return [i for i in known if i in given]

        self.exclude_kinds = ids("exclude_kinds", KIND_IDS,
                                 ["theorem"] if flag("exclude_theorems") else [])
        self.exclude_libraries = ids("exclude_libraries", LIBRARY_IDS)
        self.include_deprecated = flag("include_deprecated")
        self.include_private = flag("include_private")
        self.per_page = None
        try:
            # The cap never undercuts the backend's own page size (a forwarded --max-results).
            per_page = min(int(params.get("per_page", [""])[0]),
                           max(MAX_PAGE_SIZE, default_page_size))
            if per_page >= 1 and per_page != default_page_size:
                self.per_page = per_page
        except ValueError:
            pass

    @property
    def exclude_theorems(self):
        return "theorem" in self.exclude_kinds

    def is_advanced_default(self):
        """Whether everything but "Exclude theorems" has its default value."""
        return (self.exclude_kinds in ([], ["theorem"]) and not self.exclude_libraries
                and not self.include_deprecated and not self.include_private
                and self.per_page is None)

    def nothing_selected(self):
        """Why the settings leave nothing to search, if they do."""
        if len(self.exclude_kinds) == len(KIND_IDS):
            return "No kinds of declarations are selected in the search settings."
        if len(self.exclude_libraries) == len(LIBRARY_IDS):
            return "No libraries are selected in the search settings."
        return None

    def request_fields(self):
        """The fields of a --json-requests request. Only settings that differ from the
        defaults are sent, so that the worker's own defaults (e.g. a forwarded
        `--exclude-theorems`) still apply otherwise."""
        fields = {}
        if self.exclude_kinds:
            fields["exclude_kinds"] = self.exclude_kinds
        if self.exclude_theorems:
            # Redundant for this binary, but an older one only knows this field (and ignores
            # the others), so a mixed deployment keeps excluding theorems.
            fields["exclude_theorems"] = True
        if self.exclude_libraries:
            fields["exclude_libraries"] = self.exclude_libraries
        if self.include_deprecated:
            fields["include_deprecated"] = True
        if self.include_private:
            fields["include_private"] = True
        if self.per_page is not None:
            fields["max_results"] = self.per_page
        return fields

    def query_string(self):
        """The settings as URL parameters, each starting with `&`; empty for the defaults."""
        qs = ""
        if self.exclude_theorems:
            qs += "&exclude_theorems=on"
        other_kinds = [k for k in self.exclude_kinds if k != "theorem"]
        if other_kinds:
            qs += "&exclude_kinds=" + ",".join(other_kinds)
        if self.exclude_libraries:
            qs += "&exclude_libraries=" + ",".join(self.exclude_libraries)
        if self.include_deprecated:
            qs += "&include_deprecated=on"
        if self.include_private:
            qs += "&include_private=on"
        if self.per_page is not None:
            qs += f"&per_page={self.per_page}"
        return qs


class Loogle():
    def __init__(self):
        self.start()

    def start(self):
        cmd = [loogleBin, "--json", "--interactive", "--json-requests",
               *loogle_extra_args]
        if projectDir:
            cmd = ["lake", "-d", projectDir, "env", *cmd]
        self.loogle = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        # Block until the backend signals readiness, with a generous
        # timeout so a wedged subprocess doesn't hang the request thread
        # that's restarting it. Workers only enter the pool after this
        # returns True, so the dispatcher never hands out a worker that
        # is still loading mathlib.
        greeting = self._read_greeting(startupTimeout)
        if greeting != b"Loogle is ready.\n":
            if greeting is None:
                sys.stderr.write(
                    f"Backend did not send greeting within {startupTimeout}s.\n")
            else:
                sys.stderr.write(
                    f"Backend did not send expected greeting (got: {greeting!r}).\n")
            self.loogle.kill()
            # Reap synchronously so is_alive() in the caller sees the
            # dead subprocess immediately (kill() alone is asynchronous).
            self.loogle.wait()
            return False
        return True

    def _read_greeting(self, timeout):
        """Read the greeting line from the backend's stdout, bounded by
        `timeout` seconds. Returns the line on success, b'' on EOF, or
        None on timeout. A daemon thread does the blocking readline; on
        timeout the caller kill()s the subprocess, which makes readline
        return EOF and the thread exit cleanly."""
        result = []
        def reader():
            result.append(self.loogle.stdout.readline())
        t = threading.Thread(target=reader, daemon=True)
        t.start()
        t.join(timeout)
        if t.is_alive():
            return None
        return result[0]

    def is_alive(self):
        return self.loogle.poll() is None

    def do_query(self, query, settings, offset=0):
        # One JSON object per line; json.dumps escapes any newlines.
        request = {"query": query, **settings.request_fields()}
        if offset:
            request["offset"] = offset
        request = json.dumps(request)
        try:
            self.loogle.stdin.write(bytes(request, "utf8"));
            self.loogle.stdin.write(b"\n");
            self.loogle.stdin.flush();
            output_json = self.loogle.stdout.readline()
            output = json.loads(output_json)
            return output
        except (IOError, json.JSONDecodeError) as e:
            time.sleep(restartDelay) # to allow the process to die
            code = self.loogle.poll()
            if code == -31:
                reason, msg = "sandbox", \
                    "Backend died trying to escape the sandbox."
            elif code is not None:
                reason, msg = "died", \
                    f"The backend process died with code {code}."
            else:
                reason, msg = "unresponsive", \
                    f"Backend did not respond ({e})."
                # kill+wait so start() doesn't leave a zombie behind.
                # The crash/sandbox branches already reaped via poll().
                self.loogle.kill()
                self.loogle.wait()
            sys.stderr.write(f"{msg}\n")
            m_restarts.labels(reason).inc()
            m_errors_backend.inc()
            if self.start():
                return {"error": f"{msg} Restarting...", "_backend_error": True}
            # Restart itself failed (greeting bad). The handler will see
            # is_alive() == False and drop the worker instead of pooling
            # it. Surface that distinction to the user.
            return {"error":
                f"{msg} Backend failed to come up cleanly on restart; "
                "removing worker from pool.",
                "_backend_error": True}

    def query(self, query, settings=None, offset=0):
        settings = settings or Settings()
        m_queries.inc()
        flags = f" ({settings.query_string()[1:]})" if settings.query_string() else ""
        if offset:
            flags += f" (offset {offset})"
        print(f"Query: {json.dumps(query)}{flags}", flush=True)
        output = self.do_query(query, settings, offset)
        if "error" in output and not output.pop("_backend_error", False):
            m_errors_loogle.inc()
        # Later pages repeat the count of the first one; observe it only once.
        if "count" in output and not offset:
            m_results.observe(output["count"])
        if "heartbeats" in output:
            m_heartbeats.observe(output["heartbeats"])
        return output



pool = queue.Queue(maxsize=args.workers)

# Declared next to the pool so the binding is obvious. set_function makes
# this a pull-time gauge: the value is read at /metrics scrape time, so
# we don't have to keep an inc/dec counter in sync with pool operations.
if prometheus_client is not None:
    prometheus_client.Gauge(
        'workers_available',
        'Workers currently in the pool and ready to serve a request'
    ).set_function(pool.qsize)

def _bring_up_worker(i):
    try:
        w = Loogle()
    except Exception as e:
        sys.stderr.write(f"Worker {i} failed to start: {e}\n")
        return
    if w.loogle.poll() is not None:
        # Start() killed the subprocess (bad greeting). Leave the worker
        # out of the pool entirely so requests load-shed cleanly instead
        # of being served by a dead pipe.
        sys.stderr.write(f"Worker {i} did not come up cleanly; not adding to pool.\n")
        return
    pool.put(w)
    sys.stderr.write(f"Worker {i} ready.\n")

for i in range(args.workers):
    threading.Thread(
        target=_bring_up_worker, args=(i,), daemon=True,
        name=f"loogle-bringup-{i}").start()

def _return_or_drop_worker(worker):
    """Put a worker back in the pool, unless its restart left it dead —
    in which case the pool size effectively shrinks for the lifetime of
    the process. Counts the loss so it's visible in /metrics."""
    if worker.is_alive():
        pool.put(worker)
    else:
        m_workers_lost.inc()
        sys.stderr.write(
            "Worker is dead after attempted restart; removing from pool.\n")

DOCS_URL = "https://leanprover-community.github.io/mathlib4_docs/"

# link formatting
def locallink(query, settings=None, offset=0):
    link = f"?q={urllib.parse.quote(query)}"
    if settings is not None:
        link += settings.query_string()
    if offset:
        link += f"&offset={offset}"
    return link

def querylink(query):
    return f"https://loogle.lean-lang.org/?q={urllib.parse.quote(query)}"

def doclink(hit):
    name = hit["name"]
    modpath = hit["module"].replace(".","/")
    link = f"{DOCS_URL}{urllib.parse.quote(modpath)}.html"
    # The docs do not list private declarations, so link to their module.
    if not hit.get("private"):
        link += f"#{urllib.parse.quote(name)}"
    return link

def zulHit(hit):
    return f"[{hit['name']}]({doclink(hit)})"

def zulQuery(sugg):
    return f"[`{sugg}`]({querylink(sugg)})"

def settings_panel(settings):
    """The "Advanced settings" below the "Exclude theorems" box. It is open when any of
    its settings differs from the default. The kind and library boxes have no name;
    the submit handler turns the unticked ones into the hidden fields. Each group of
    boxes has "Select all" / "Clear all" buttons (handled by the page's script)."""
    def box(attr, id, label, title, checked):
        return (f'<label title="{html.escape(title)}"><input type="checkbox" '
                f'{attr}="{id}"{" checked" if checked else ""}>{html.escape(label)}</label>')
    kinds = "".join(box("data-kind", k, label, title, k not in settings.exclude_kinds)
                    for k, label, title in KINDS)
    libraries = "".join(
        box("data-library", l, label, title, l not in settings.exclude_libraries)
        for l, label, title in LIBRARIES)
    per_page = settings.per_page or default_page_size
    sizes = sorted(set(PAGE_SIZES) | {default_page_size, per_page})
    options = "".join(f'<option value="{n}"{" selected" if n == per_page else ""}>{n}</option>'
                      for n in sizes)
    other_kinds = ",".join(k for k in settings.exclude_kinds if k != "theorem")
    def legend(text):
        return (f'<legend>{text}<span class="selectall">'
                '<button type="button" data-select="all">Select all</button>'
                '<button type="button" data-select="none">Clear all</button></span></legend>')
    return f"""
        <details id="settings"{"" if settings.is_advanced_default() else " open"}>
        <summary>Advanced settings</summary>
        <fieldset>{legend("Kinds of declarations")}{kinds}</fieldset>
        <input type="hidden" name="exclude_kinds" value="{html.escape(other_kinds)}">
        <fieldset>{legend("Libraries")}{libraries}</fieldset>
        <input type="hidden" name="exclude_libraries" value="{html.escape(",".join(settings.exclude_libraries))}">
        <fieldset>{legend("Also include")}
        <label title="Declarations marked @[deprecated]. They are shown struck through."><input type="checkbox" name="include_deprecated" value="on"{" checked" if settings.include_deprecated else ""}>Deprecated declarations</label>
        <label title="Private declarations written by people (not auto-generated ones). They are listed under the name they were declared with."><input type="checkbox" name="include_private" value="on"{" checked" if settings.include_private else ""}>Private declarations</label>
        </fieldset>
        <fieldset><legend>Results per page</legend>
        <select name="per_page" data-default="{default_page_size}">{options}</select>
        </fieldset>
        </details>"""


# Lets browsers offer Loogle as a search engine (nomeata/loogle#14).
OPENSEARCH_TEMPLATE = """<?xml version="1.0" encoding="UTF-8"?>
<OpenSearchDescription xmlns="http://a9.com/-/spec/opensearch/1.1/"
                       xmlns:moz="http://www.mozilla.org/2006/browser/search/">
  <ShortName>Loogle+</ShortName>
  <Description>Search Lean and Mathlib declarations</Description>
  <InputEncoding>UTF-8</InputEncoding>
  <Image width="512" height="512" type="image/png">{base}/loogle.png</Image>
  <Url type="text/html" method="get" template="{base}/?q={{searchTerms}}"/>
  <Url type="application/json" method="get" template="{base}/json?q={{searchTerms}}"/>
  <Url type="application/opensearchdescription+xml" rel="self" template="{base}/opensearch.xml"/>
  <moz:SearchForm>{base}/</moz:SearchForm>
</OpenSearchDescription>
"""

# Host header values we are willing to echo back into the descriptor.
HOST_RE = re.compile(r"^[A-Za-z0-9.\-]+(:[0-9]+)?$|^\[[0-9A-Fa-f:.]+\](:[0-9]+)?$")

HandlerBase = prometheus_client.MetricsHandler if prometheus_client is not None \
    else BaseHTTPRequestHandler

class MyHandler(HandlerBase):

    def return404(self):
        self.send_response(404)
        self.send_header("Content-type", "text/plain")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "User-Agent, X-Loogle-Client")
        self.end_headers()
        self.wfile.write(b"Not found.\n")

    def return400(self):
        self.send_response(400)
        self.send_header("Content-type", "text/plain")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "User-Agent, X-Loogle-Client")
        self.end_headers()
        try:
            self.wfile.write(b"Invalid request.\n")
        except BrokenPipeError:
            # browsers seem to like to close this early
            pass

    def return503(self, content_type, body):
        self.send_response(503)
        self.send_header("Content-type", content_type)
        self.send_header("Retry-After", "5")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "User-Agent, X-Loogle-Client")
        self.end_headers()
        try:
            self.wfile.write(body)
        except BrokenPipeError:
            pass

    def returnRedirect(self, url):
        self.send_response(302)
        self.send_header("Location", url)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "User-Agent, X-Loogle-Client")
        self.end_headers()

    def returnJSON(self, data):
        self.send_response(200)
        self.send_header("Content-type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "User-Agent, X-Loogle-Client")
        self.end_headers()
        try:
            self.wfile.write(bytes(json.dumps(data), "utf8"))
        except BrokenPipeError:
            pass

    def returnPNG(self, data):
        self.send_response(200)
        self.send_header("Content-type", "image/png")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "User-Agent, X-Loogle-Client")
        self.end_headers()
        try:
            self.wfile.write(data)
        except BrokenPipeError:
            pass

    def base_url(self):
        """The URL this instance is reached at, without trailing slash."""
        if publicUrl:
            return publicUrl
        host = self.headers.get("host", "") or ""
        if not HOST_RE.match(host):
            host = f"{hostName}:{serverPort}"
        proto = self.headers.get("x-forwarded-proto", "") or ""
        proto = proto.split(",")[0].strip().lower()
        if proto not in ("http", "https"):
            proto = "http"
        return f"{proto}://{host}"

    def returnOpenSearch(self):
        body = OPENSEARCH_TEMPLATE.format(base=html.escape(self.base_url()))
        self.send_response(200)
        self.send_header("Content-type",
                         "application/opensearchdescription+xml; charset=utf-8")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        try:
            self.wfile.write(body.encode("utf-8"))
        except BrokenPipeError:
            pass

    def do_OPTIONS(self):
        url = urllib.parse.urlparse(self.path)
        if url.path == "/json":
            self.send_response(200)
            self.send_header("Content-type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "GET")
            self.send_header("Access-Control-Allow-Headers", "User-Agent, X-Loogle-Client")
            self.end_headers()
        else:
            self.return404()

    def do_POST(self):
        try:
            url = urllib.parse.urlparse(self.path)
            if url.path != "/zulipbot":
                self.return404()
                return

            if self.headers.get_content_type() != 'application/json':
                self.send_response(400)
                self.end_headers()
                return
            m_client.labels("zulip").inc()

            length = int(self.headers.get('content-length'))
            message = json.loads(self.rfile.read(length))

            m = re.search(r'@\*\*loogle\*\*[:,\?]?\s*(.*)$', message['data'], flags = re.MULTILINE)
            if m:
                query = m.group(1)
            else:
                query = message['data'].split('\n', 1)[0]

            try:
                worker = pool.get(block=False)
            except queue.Empty:
                m_load_shed.inc()
                self.returnJSON({ "content":
                    "🛑 Loogle+ is currently under load, please try again in a moment." })
                return
            try:
                result = worker.query(query)
            finally:
                _return_or_drop_worker(worker)

            if "error" in result:
                if "\n" in result['error']:
                    reply = f"❗\n```\n{result['error']}\n```"
                else:
                    reply = f"❗ {result['error']}"
                if "suggestions" in result:
                    suggs = result["suggestions"]
                    reply += "\n"

                    if len(suggs) == 1:
                        reply += f"Did you mean {zulQuery(suggs[0])}?"
                    elif len(suggs) == 2:
                        reply += f"Did you mean {zulQuery(suggs[0])} or {zulQuery(suggs[1])}?"
                    else:
                        reply += f"Did you mean {zulQuery(suggs[0])}, {zulQuery(suggs[1])}, or [something else]({querylink(query)})?"

            else:
                hits = result["hits"]
                if len(hits) == 0:
                    reply = f"🤷 nothing found"
                elif len(hits) == 1:
                    reply = f"🔍 {zulHit(hits[0])}"
                elif len(hits) == 2:
                    reply = f"🔍 {zulHit(hits[0])}, {zulHit(hits[1])}"
                else:
                    n = result["count"] - 2
                    reply = f"🔍 {zulHit(hits[0])}, {zulHit(hits[1])}, and [{n} more]({querylink(query)})"
            self.returnJSON({ "content": reply })
        except BrokenPipeError:
            # browsers seem to like to close this early
            pass

    def do_GET(self):
        try:
            query = ""
            result = {}
            overloaded = False
            url = urllib.parse.urlparse(self.path)
            want_json = False
            settings = Settings()
            user_agent = self.headers.get("user-agent", "") or ""

            if url.path == "/loogle.png":
               self.returnPNG(icon)
               return
            if url.path == "/loogle-banner.png":
               self.returnPNG(banner)
               return
            if url.path == "/opensearch.xml":
               self.returnOpenSearch()
               return
            if user_agent == "Python-urllib/3.12":
                m_errors_denylist.inc()
                self.send_response(403)
                self.send_header("Content-type", "text/plain")
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Access-Control-Allow-Headers", "User-Agent, X-Loogle-Client")
                self.end_headers()
                try:
                    self.wfile.write(
                        b"Your requests are causing issues on this loogle "
                        b"instance. Please contact Joachim Breitner on "
                        b"https://leanprover.zulipchat.com/\n")
                except BrokenPipeError:
                    pass
                return
            if url.path == "/json":
                want_json = True
            elif url.path == "/metrics":
                if prometheus_client is None:
                    self.send_response(500)
                    self.send_header("Content-type", "text/plain")
                    self.end_headers()
                    try:
                        self.wfile.write(
                            b"The /metrics endpoint requires the "
                            b"'prometheus_client' Python package, which is "
                            b"not installed. Install it (e.g. `pip install "
                            b"prometheus_client`) and restart the server.\n")
                    except BrokenPipeError:
                        pass
                    return
                return super(MyHandler, self).do_GET()
            elif url.path != "/":
                self.return404()
                return

            url_query = url.query
            params = urllib.parse.parse_qs(url_query)
            settings = Settings(params)
            try:
                offset = max(0, int(params.get("offset", ["0"])[0]))
            except ValueError:
                offset = 0
            if "q" in params and len(params["q"]) == 1:
                if "meta-externalagent" in user_agent:
                        m_client.labels("meta-agent").inc()
                elif want_json:
                    if self.headers.get("x-loogle-client", "") == "loogle-web":
                        # "Show more" on the web page
                        m_client.labels("web").inc()
                    elif "lean4/" in self.headers.get("x-loogle-client", ""):
                        m_client.labels("vscode-lean4").inc()
                    elif "LeanSearchClient" in user_agent:
                        m_client.labels("LeanSearchClient").inc()
                    elif "vscode" in user_agent:
                        m_client.labels("vscode-loogle").inc()
                    elif "lean.nvim" in user_agent:
                        m_client.labels("nvim").inc()
                    elif "lean+nvim" in user_agent:
                        m_client.labels("nvim").inc()
                    elif "lean-lsp-mcp" in user_agent:
                        m_client.labels("lean-lsp-mcp").inc()
                    elif "AutoLeanPaper" in user_agent:
                        m_client.labels("AutoLeanPaper").inc()
                    else:
                        m_client.labels("json").inc()
                else:
                    m_client.labels("web").inc()

                query = params["q"][0].strip().removeprefix("#find ").strip()
                if query and settings.nothing_selected():
                    result = {"error": settings.nothing_selected()}
                elif query:
                    query = re.sub(r'\s', ' ', query, flags=re.UNICODE)
                    try:
                        worker = pool.get(block=False)
                    except queue.Empty:
                        m_load_shed.inc()
                        overloaded = True
                    else:
                        try:
                            result = worker.query(query, settings, offset)
                        finally:
                            _return_or_drop_worker(worker)

                if "lucky" in params and not overloaded:
                    if "hits" in result and len(result["hits"]) >= 1:
                        self.returnRedirect(doclink(result["hits"][0]))
                        return


            if want_json:
                if overloaded:
                    self.return503("application/json", bytes(json.dumps(
                        {"error": "Loogle+ is currently under load, please try again later."}),
                        "utf8"))
                    return
                self.returnJSON(result)
                return

            self.send_response(503 if overloaded else 200)
            self.send_header("Content-type", "text/html")
            if overloaded:
                self.send_header("Retry-After", "5")
            self.end_headers()
            self.wfile.write(bytes("""
                <!doctype html>
                <html lang="en">
                <head>
                <meta charset="utf-8">
                <meta name="viewport" content="width=device-width, initial-scale=1">
                <link rel="stylesheet"
                      href="https://unpkg.com/chota@0.9.2/dist/chota.min.css"
                      integrity="sha384-A2UBIkgVTcNWgv+snhw7PKvU/L9N0JqHwgwDwyNcbsLiVhGG5KAuR64N4wuDYd99"
                      crossorigin="anonymous">
                <link rel="modulepreload"
                      href="https://esm.sh/@leanprover/unicode-input@0.1.9/es2022/unicode-input.mjs"
                      integrity="sha384-6mYLLqtU9qw2CfSz+CFvJA7+8ze+gepM8E6hmkMzNWforMg65FHPr+czOxPwvvPn"
                      crossorigin="anonymous">
                <link rel="modulepreload"
                      href="https://esm.sh/@leanprover/unicode-input-component@0.2.0/es2022/unicode-input-component.mjs"
                      integrity="sha384-8zfB8mBMFzGtqlqp+ueFklzOHnO/tHTwS8OcP9B5Wgcxn/LHrht5S2PboihtKYKF"
                      crossorigin="anonymous">
                <style>
                  @import url('https://cdnjs.cloudflare.com/ajax/libs/juliamono/0.061/juliamono.css');
                  :root {
                    --font-family-mono: 'JuliaMono', monospace;
                  }

                  /* Browser fix for unicode editing */
                  .textinput { white-space: -moz-pre-space; }

                  /* Copied from chota for textinput */
                  .textinput {
                      font-family: inherit;
                      padding: 0.8rem 1rem;
                      border-radius: 4px;
                      border: 1px solid var(--color-lightGrey);
                      font-size: 1em;
                      -webkit-transition: all 0.2s ease;
                      transition: all 0.2s ease;
                      display: block;
                      width: 100%;
                    }
                   .textinput:focus {
                      outline: none;
                      border-color: var(--color-primary);
                      box-shadow: 0 0 1px var(--color-primary);
                    }

                    /* Search options below the query */
                    .searchoptions { margin-top: 0.5rem; font-size: 0.9em; }
                    .searchoptions input { margin-right: 0.3rem; }
                    .searchoptions details { margin-top: 0.3rem; }
                    .searchoptions summary { cursor: pointer; color: var(--color-darkGrey); }
                    .searchoptions fieldset {
                      border: none; padding: 0; margin: 0.4rem 0 0 1rem;
                    }
                    .searchoptions legend { padding: 0; font-weight: bold; }
                    .searchoptions fieldset label { margin-right: 1.2rem; white-space: nowrap; }
                    .searchoptions .selectall button {
                      background: none; border: none; padding: 0; margin-left: 0.8rem;
                      font: inherit; font-weight: normal;
                      text-transform: none; letter-spacing: normal;
                      color: var(--color-primary); cursor: pointer;
                    }
                    .searchoptions .selectall button:hover { text-decoration: underline; }
                    /* chota draws the arrow at the right of the content box, which with
                       `width: auto` ends right after the text; put it in the right padding. */
                    .searchoptions select {
                      width: auto; padding: 0.1rem 2rem 0.1rem 0.5rem;
                      background-origin: padding-box; background-position: right 0.7rem center;
                    }

                    /* Notes next to a hit */
                    .note {
                      font-size: 0.75em; color: var(--color-darkGrey);
                      border: 1px solid var(--color-lightGrey); border-radius: 3px;
                      padding: 0 0.3em;
                    }

                    /* Copy buttons */
                    span.copy { cursor: pointer; }
                </style>
                <link rel="icon" type="image/png" href="loogle.png" />
                <link rel="search" type="application/opensearchdescription+xml"
                      title="Loogle+" href="opensearch.xml" />
                <meta name="twitter:card" content="summary_large_image">
                <meta name="twitter:title" content="Loogle+ - Search Lean and Mathlib">
                <meta name="twitter:description" content="Loogle+ is a search tool for finding definitions, theorems, and lemmas in Lean 4 and Mathlib.">
                <meta name="twitter:image" content="https://loogle.lean-lang.org/loogle-banner.png">
                
                <meta property="og:title" content="Loogle+ - Search Lean and Mathlib">
                <meta property="og:description" content="Loogle+ is a search tool for finding definitions, theorems, and lemmas in Lean 4 and Mathlib.">
                <meta property="og:image" content="https://loogle.lean-lang.org/loogle-banner.png">
                <meta property="og:url" content="https://loogle.lean-lang.org/">

                <title>Loogle+!</title>
            """, "utf-8"))
            self.wfile.write(bytes(os.environ.get('LOOGLE_HEAD',""),"utf-8"))
            self.wfile.write(bytes(f"""
                </head>
                <body autocomplete="off" autocorrect="off" autocapitalize="off" spellcheck="false">
                <main class="container">

                <section>
                <h1><a href="." style="color:#333;">Loogle<span style="color:#d00;">+</span>!</a></h1>
            """, "utf-8"))
            self.wfile.write(bytes(f"""
                <form method="GET" id="queryform">
                <div class="grouped">
                <input id="hiddenquery" type="hidden" name="q" value=""/>
                <div class="textinput" id="query" name="q" contenteditable="true" autofocus="true" autocorrect="false">{html.escape(query)}</div>
                <button type="submit" id="submit">#find</button>
                <button type="submit" name="lucky" value="yes" title="Directly jump to the documentation of the first hit.">#lucky</button>
                </div>
                <div class="searchoptions">
                <label title="Omit declarations whose type is a proposition: theorems and lemmas, but also e.g. instances of Prop-valued classes such as Nontrivial or Fact."><input type="checkbox" id="exclude_theorems" name="exclude_theorems" value="on"{" checked" if settings.exclude_theorems else ""}>Exclude theorems</label>
                {settings_panel(settings)}
                </div>
                </form>
                </section>
            """, "utf-8"))
            if overloaded:
                self.wfile.write(b"""
                    <h2>Loogle+ is currently under load</h2>
                    <p>All worker processes are busy. Please try again in a few seconds.</p>
                """)
            if "error" in result:
                self.wfile.write(bytes(f"""
                    <h2>Error</h2>
                    <pre>{html.escape(result['error'])}</pre>
                """, "utf-8"))
            if "header" in result:
                self.wfile.write(b"""
                    <h2>Result</h2>
                """)
                # The backend ends the header with a line saying which hits it
                # returned ("only the first N", "X to Y", "none"). It goes in
                # its own span so that "Show more" can keep it up to date.
                header_lines = result['header'].rstrip("\n").split("\n")
                shown_note = ""
                if re.match(r"Of these, (only the first \d+|\d+ to \d+|none) are shown",
                            header_lines[-1]):
                    shown_note = header_lines.pop()
                self.wfile.write(bytes(f"""
                    <p>{html.escape(chr(10).join(header_lines))}
                    <span id="shownote">{html.escape(shown_note)}</span></p>
                """, "utf-8"))
            if "hits" in result:
                self.wfile.write(bytes(f"""
                    <ul id="hits">
                """, "utf-8"))
                for hit in result["hits"]:
                    name = hit["name"]
                    mod = hit["module"]
                    type = hit["type"]
                    label = html.escape(name)
                    if hit.get("deprecated"):
                        label = f"<s>{label}</s>"
                    notes = "".join(f' <span class="note">{note}</span>'
                                    for note in ("private", "deprecated") if hit.get(note))
                    self.wfile.write(bytes(f"""
                        <li><a href="{html.escape(doclink(hit))}">{label}</a>{notes} <small><span class="copy" title="Copy to clipboard" data-text="{html.escape(name)}">📋</span> {html.escape(mod)}</small><br><tt>{html.escape(type)}</tt></li>
                    """, "utf-8"))
                self.wfile.write(b"""
                    </ul>
                """)
                shown = offset + len(result["hits"])
                count = result.get("count", 0)
                if result["hits"] and count > shown:
                    # Without JS this is a link to the next page; the script
                    # below instead appends the next page in place.
                    # The page was full (else count == shown), so its size is
                    # the backend's page size (--max-results).
                    more = min(len(result["hits"]), count - shown)
                    self.wfile.write(bytes(f"""
                        <p><a class="button" id="showmore"
                              href="{html.escape(locallink(query, settings, shown))}"
                              data-query="{html.escape(query)}"
                              data-settings="{html.escape(settings.query_string())}"
                              data-first="{offset}" data-offset="{shown}" data-count="{count}"
                              data-docs="{html.escape(DOCS_URL)}"
                           >Show {more} more</a>
                           <small id="showmore-status">({shown} of {count} shown)</small></p>
                    """, "utf-8"))
            if "suggestions" in result:
                self.wfile.write(b'<h2>Did you maybe mean</h2><ul>')
                for sugg in result["suggestions"]:
                    link = locallink(sugg, settings)
                    self.wfile.write(bytes(f'<li>🔍 <a href="{html.escape(link)}"><code>{html.escape(sugg)}</code></a></li>', "utf-8"))
                self.wfile.write(b'</ul>')

            self.wfile.write(blurb)

            footer = (
                f'<p><small>This is Loogle+ revision '
                f'<a href="https://github.com/nomeata/loogle/commit/{rev1}">'
                f'<code>{rev1[:7]}</code></a>'
            )
            if project_info is not None:
                name = html.escape(project_info['name'])
                rev = project_info['rev']
                short = rev[:7]
                if project_info['github_url']:
                    footer += (
                        f' serving {name} revision '
                        f'<a href="{project_info["github_url"]}">'
                        f'<code>{short}</code></a>'
                    )
                else:
                    footer += f' serving {name} revision <code>{short}</code>'
            footer += '</small></p>'
            self.wfile.write(bytes(footer, "utf-8"))

            self.wfile.write(b"""
                </main>
                <script type="module">
                import { InputAbbreviationRewriter } from "https://esm.sh/@leanprover/unicode-input-component@0.2.0";
                const queryInput = document.getElementById('query');
                const hiddenInput = document.getElementById('hiddenquery');
                const form = document.getElementById('queryform');
                const submitButton = document.getElementById('submit');
                const rewriter = new InputAbbreviationRewriter(
                    { abbreviationCharacter: "\\\\",
                      customTranslations: [],
                      eagerReplacementEnabled: true },
                    queryInput,
                )
                queryInput.addEventListener('keydown', event => {
                    if (event.key === 'Enter') {
                        event.preventDefault();
                        submitButton.click();
                    }
                })
                form.addEventListener('submit', event => {
                    hiddenInput.value = queryInput.innerText;
                    // Turn the unticked boxes of the search settings into the
                    // exclude_kinds / exclude_libraries parameters, and leave out
                    // settings that have their default value.
                    const unticked = attr => [...form.querySelectorAll(`input[${attr}]`)]
                        .filter(box => !box.checked)
                        .map(box => box.getAttribute(attr))
                        .filter(id => id !== 'theorem');  // that is exclude_theorems
                    for (const [field, attr] of [['exclude_kinds', 'data-kind'],
                                                 ['exclude_libraries', 'data-library']]) {
                        const input = form.elements[field];
                        input.value = unticked(attr).join(',');
                        input.disabled = !input.value;
                    }
                    const perPage = form.elements['per_page'];
                    perPage.disabled = perPage.value === perPage.dataset.default;
                })
                // "Exclude theorems" and the "Theorems" box of the settings are one setting.
                const excludeTheorems = document.getElementById('exclude_theorems');
                const theoremsBox = form.querySelector('input[data-kind="theorem"]');
                excludeTheorems.addEventListener('change', () => {
                    theoremsBox.checked = !excludeTheorems.checked;
                });
                theoremsBox.addEventListener('change', () => {
                    excludeTheorems.checked = !theoremsBox.checked;
                });
                // "Select all" / "Clear all" of a group of boxes. Changed boxes get a
                // change event, so that the "Theorems" box updates "Exclude theorems".
                form.addEventListener('click', event => {
                    const button = event.target.closest('button[data-select]');
                    if (!button) return;
                    const checked = button.dataset.select === 'all';
                    for (const box of button.closest('fieldset')
                                            .querySelectorAll('input[type=checkbox]')) {
                        if (box.checked !== checked) {
                            box.checked = checked;
                            box.dispatchEvent(new Event('change'));
                        }
                    }
                });

                // Implement the copy buttons (delegated, so appended hits work too)
                document.addEventListener('click', event => {
                    const el = event.target.closest('span.copy');
                    if (el) navigator.clipboard.writeText(el.getAttribute('data-text'));
                });

                // "Show more": fetch the next page from /json and append it
                const showMore = document.getElementById('showmore');
                if (showMore) {
                    const status = document.getElementById('showmore-status');
                    const shownNote = document.getElementById('shownote');
                    const first = parseInt(showMore.dataset.first);
                    const hitList = document.getElementById('hits');
                    const docs = showMore.dataset.docs;
                    const count = parseInt(showMore.dataset.count);
                    // Like Python's urllib.parse.quote (as used by doclink)
                    const quote = s => encodeURIComponent(s)
                        .replace(/[!'()*]/g, c => '%' + c.charCodeAt(0).toString(16).toUpperCase())
                        .replace(/%2F/g, '/');
                    const renderHit = hit => {
                        const li = document.createElement('li');
                        const a = document.createElement('a');
                        a.href = docs + quote((hit.module || '').replaceAll('.', '/')) + '.html' +
                            (hit.private ? '' : '#' + quote(hit.name));
                        if (hit.deprecated) {
                            const s = document.createElement('s');
                            s.textContent = hit.name;
                            a.append(s);
                        } else {
                            a.textContent = hit.name;
                        }
                        const notes = ['private', 'deprecated'].filter(note => hit[note])
                            .flatMap(note => {
                                const span = document.createElement('span');
                                span.className = 'note';
                                span.textContent = note;
                                return [' ', span];
                            });
                        const small = document.createElement('small');
                        const copy = document.createElement('span');
                        copy.className = 'copy';
                        copy.title = 'Copy to clipboard';
                        copy.dataset.text = hit.name;
                        copy.textContent = '\\u{1F4CB}';
                        small.append(copy, ' ' + (hit.module || ''));
                        const tt = document.createElement('tt');
                        tt.textContent = hit.type;
                        li.append(a, ...notes, ' ', small, document.createElement('br'), tt);
                        return li;
                    };
                    let loading = false;
                    showMore.addEventListener('click', async event => {
                        // Let modified clicks (new tab/window) follow the link
                        if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
                        event.preventDefault();
                        if (loading) return;
                        loading = true;
                        const label = showMore.textContent;
                        showMore.textContent = 'Loading\\u2026';
                        try {
                            const offset = parseInt(showMore.dataset.offset);
                            const url = 'json?q=' + encodeURIComponent(showMore.dataset.query) +
                                showMore.dataset.settings + '&offset=' + offset;
                            const resp = await fetch(url, { headers: { 'X-Loogle-Client': 'loogle-web' } });
                            const data = await resp.json();
                            if (data.error) throw new Error(data.error);
                            const hits = data.hits || [];
                            hitList.append(...hits.map(renderHit));
                            const shown = offset + hits.length;
                            status.textContent = `(${shown} of ${count} shown)`;
                            if (shownNote && shownNote.textContent) {
                                shownNote.textContent =
                                    first > 0 ? `Of these, ${first + 1} to ${shown} are shown.`
                                    : shown < count ? `Of these, only the first ${shown} are shown.`
                                    : '';
                            }
                            if (hits.length === 0 || shown >= count) {
                                showMore.remove();
                                return;
                            }
                            showMore.dataset.offset = shown;
                            showMore.href = showMore.href.replace(/offset=\\d+/, 'offset=' + shown);
                            showMore.textContent = `Show ${Math.min(hits.length, count - shown)} more`;
                        } catch (e) {
                            showMore.textContent = label;
                            status.textContent = `(failed to load more: ${e.message})`;
                        } finally {
                            loading = false;
                        }
                    });
                }
                </script>
                </body>
                </html>
            """)
        except BrokenPipeError:
            # browsers seem to like to close this early
            pass

if __name__ == "__main__":
    webServer = ThreadingHTTPServer((hostName, serverPort), MyHandler)
    print("Server started http://%s:%s" % (hostName, serverPort), flush=True)

    try:
        webServer.serve_forever()
    except KeyboardInterrupt:
        pass

    webServer.server_close()
    print("Server stopped.")
