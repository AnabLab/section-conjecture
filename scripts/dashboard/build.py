#!/usr/bin/env python3
"""Build the project dashboard that GitHub Pages serves (.github/workflows/dashboard.yml).

    python3 scripts/dashboard/build.py OUT_DIR              # collect, then write the site
    python3 scripts/dashboard/build.py OUT_DIR --data FILE  # write the site from a saved data.json

Read-only. It reads GitHub with `gh` (issues, pull requests, merge queue, CI runs, and
the open goals that CI publishes in the release `check-main`) and the git history and
sources of this checkout. It writes OUT_DIR/index.html and OUT_DIR/data.json.
Only the Python standard library is used.
"""
import base64
import datetime as dt
import html
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import time

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GH = f"https://github.com/{REPO}"
# A written status of the project (status.md), kept on its own branch so that updating it needs
# neither CI nor the merge queue. section-reporter rewrites it at each hourly survey.
NOTES_BRANCH = "dashboard-notes"
MARK = re.compile(r"<!-- task: (\S+) -->")
WHERE = re.compile(r"\*\*Where:\*\* \[([^\]:]+):(\d+)\]")
AREAS = [  # label, title, path prefix (scripts/sync-issues.py assigns the labels the same way)
    ("area:part-i", "Part I (§§2–9)", "SectionConjecture/PartI"),
    ("area:logbound", "Logarithm bound (L), Parts II–III", "SectionConjecture/LogBound"),
    ("area:foundations", "Foundations", None),
    ("area:inputs", "Inputs", "SectionConjecture/Inputs"),
]
ATTENTION = ["main-broken", "statement", "math-issue", "infra", "question"]
# Phase 2 proves the inputs that phase 1 assumes. Its goals live here, and their issues are
# labelled area:phase-2 (scripts/sync-issues.py). They never count toward phase 1.
PHASE2_DIR, PHASE2_NS, PHASE2_LABEL = "SectionConjecture/Phase2/", "SectionConjecture.Phase2.", "area:phase-2"
# The inputs that phase 2 proves, each with the module that proves it (blueprint/Phase2.md).
# A phase-2 goal leads to an input if that module imports its file, even indirectly.
PHASE2_INPUTS = [("The p-adic section conjecture", "SectionConjecture.Phase2.PAdicSection"),
                 ("Abelian Zilber–Pink", "SectionConjecture.Phase2.AbelianZP")]


# ---------------------------------------------------------------- collecting

def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def graphql(query, **variables):
    owner, name = REPO.split("/")
    args = ["api", "graphql", "-f", f"query={query}", "-f", f"owner={owner}", "-f", f"name={name}"]
    for k, v in variables.items():
        if v is not None:
            args += ["-f", f"{k}={v}"]
    out = json.loads(gh(*args))
    if out.get("errors"):
        raise RuntimeError(out["errors"])
    return out["data"]["repository"]


def paginate(query, field, max_pages=50):
    cursor, out = None, []
    for _ in range(max_pages):
        page = graphql(query, cursor=cursor)[field]
        out += page["nodes"]
        if not page["pageInfo"]["hasNextPage"]:
            break
        cursor = page["pageInfo"]["endCursor"]
    return out


TASKS_Q = """query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){
 issues(labels:["task"],first:100,after:$cursor,orderBy:{field:CREATED_AT,direction:ASC}){
  pageInfo{hasNextPage endCursor}
  nodes{number title state createdAt closedAt body labels(first:30){nodes{name}}
        assignees(first:10){nodes{login}}}}}}"""

WORK_Q = """query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){
 issues(labels:["work-item"],first:100,after:$cursor,orderBy:{field:CREATED_AT,direction:ASC}){
  pageInfo{hasNextPage endCursor}
  nodes{number title state createdAt closedAt labels(first:30){nodes{name}}
        assignees(first:10){nodes{login}} blockedBy(first:50){nodes{number state}}}}}}"""

PROJECTS_Q = """query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){
 issues(labels:["project"],first:50,after:$cursor,orderBy:{field:CREATED_AT,direction:ASC}){
  pageInfo{hasNextPage endCursor}
  nodes{number title state createdAt closedAt labels(first:30){nodes{name}}
        subIssues(first:100){totalCount nodes{number state labels(first:30){nodes{name}}
         assignees(first:10){nodes{login}}}}}}}}"""

ISSUES_Q = """query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){
 issues(states:OPEN,first:100,after:$cursor,orderBy:{field:CREATED_AT,direction:ASC}){
  pageInfo{hasNextPage endCursor}
  nodes{number title createdAt author{login} labels(first:30){nodes{name}}}}}}"""

PRS_Q = """query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){
 pullRequests(first:100,after:$cursor,orderBy:{field:CREATED_AT,direction:DESC}){
  pageInfo{hasNextPage endCursor}
  nodes{number title state createdAt mergedAt author{login}}}}}"""

OPEN_PRS_Q = """query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){
 pullRequests(states:OPEN,first:50,after:$cursor,orderBy:{field:CREATED_AT,direction:ASC}){
  pageInfo{hasNextPage endCursor}
  nodes{number title isDraft createdAt updatedAt author{login} mergeStateStatus
   mergeQueueEntry{position state}
   closingIssuesReferences(first:50){nodes{number}}
   commits(last:1){nodes{commit{statusCheckRollup{contexts(first:60){nodes{__typename
    ... on CheckRun{name status conclusion}
    ... on StatusContext{context state description}}}}}}}}}}}"""

QUEUE_Q = """query($owner:String!,$name:String!){repository(owner:$owner,name:$name){
 mergeQueue(branch:"main"){entries(first:100){nodes{position state enqueuedAt
  pullRequest{number title author{login}}}}}}}"""


def labels_of(node):
    return [l["name"] for l in node["labels"]["nodes"]]


def collect_tasks():
    out = []
    for i in paginate(TASKS_Q, "issues"):
        m, w = MARK.search(i["body"] or ""), WHERE.search(i["body"] or "")
        labels = labels_of(i)
        holders = [l[3:] for l in labels if l.startswith("by:")]
        holders += [a["login"] for a in i["assignees"]["nodes"]
                    if a["login"].lower() not in {h.lower() for h in holders}]
        out.append({"number": i["number"], "title": i["title"], "state": i["state"],
                    "createdAt": i["createdAt"], "closedAt": i["closedAt"],
                    "goal": m.group(1) if m else None, "file": w.group(1) if w else None,
                    "labels": labels, "holders": holders})
    return out


def collect_work_items():
    """Issues labelled `work-item`: a definition or statement to write, with no sorry on main
    (scripts/work-items.py). `blockedBy` holds the issues an item waits for."""
    out = []
    for i in paginate(WORK_Q, "issues"):
        labels = labels_of(i)
        holders = [l[3:] for l in labels if l.startswith("by:")]
        holders += [a["login"] for a in i["assignees"]["nodes"]
                    if a["login"].lower() not in {h.lower() for h in holders}]
        out.append({"number": i["number"], "title": i["title"], "state": i["state"],
                    "createdAt": i["createdAt"], "closedAt": i["closedAt"], "labels": labels,
                    "holders": holders, "waits": sorted(b["number"] for b in i["blockedBy"]["nodes"]
                                                         if b["state"] == "OPEN")})
    return out


def collect_projects():
    """Issues labelled `project`: a shared plan that collects the parts of a large result.
    The parts (goals and work items) are its sub-issues on GitHub and are claimed one by one;
    the plan itself has no owner."""
    out = []
    for i in paginate(PROJECTS_Q, "issues"):
        parts = []
        for q in i["subIssues"]["nodes"]:
            ls = labels_of(q)
            holders = [l[3:] for l in ls if l.startswith("by:")]
            holders += [a["login"] for a in q["assignees"]["nodes"]
                        if a["login"].lower() not in {h.lower() for h in holders}]
            parts.append({"number": q["number"], "state": q["state"], "holders": holders})
        out.append({"number": i["number"], "title": i["title"], "state": i["state"],
                    "createdAt": i["createdAt"], "closedAt": i["closedAt"], "labels": labels_of(i),
                    "parts": parts, "closed_parts": sum(q["state"] == "CLOSED" for q in parts),
                    "n_parts": i["subIssues"]["totalCount"]})
    return out


def collect_issues():
    return [{"number": i["number"], "title": i["title"], "createdAt": i["createdAt"],
             "author": (i["author"] or {}).get("login", "ghost"), "labels": labels_of(i)}
            for i in paginate(ISSUES_Q, "issues") if "task" not in labels_of(i)]


def collect_prs():
    return [{"number": p["number"], "title": p["title"], "state": p["state"],
             "createdAt": p["createdAt"], "mergedAt": p["mergedAt"],
             "author": (p["author"] or {}).get("login", "ghost")}
            for p in paginate(PRS_Q, "pullRequests", max_pages=30)]


def pr_status(p):
    """One word for where an open pull request stands, and a sentence explaining it."""
    rollup = (p["commits"]["nodes"] or [{}])[0].get("commit", {}).get("statusCheckRollup") or {}
    checks = {}
    for c in rollup.get("contexts", {}).get("nodes", []):
        if c["__typename"] == "CheckRun":
            checks[c["name"]] = (c["conclusion"] or c["status"] or "").upper()
        else:
            checks[c["context"]] = (c["state"] or "").upper(), c.get("description") or ""
    build = checks.get("build")
    review, review_why = checks.get("review", ("", ""))
    if p["mergeQueueEntry"]:
        return "queued", f"in the merge queue, position {p['mergeQueueEntry']['position']}"
    if p["isDraft"]:
        return "draft", "draft: work in progress"
    if p["mergeStateStatus"] == "DIRTY":
        return "conflict", "has conflicts with main"
    if build in ("FAILURE", "TIMED_OUT", "STARTUP_FAILURE", "ACTION_REQUIRED"):
        return "failing", "the build check failed"
    if build != "SUCCESS":
        return "building", "CI is running"
    if review != "SUCCESS":
        return "review", review_why or "waiting for a review"
    return "ready", "checks passed; waiting to be queued"


def collect_open_prs():
    out = []
    for p in paginate(OPEN_PRS_Q, "pullRequests", max_pages=10):
        state, why = pr_status(p)
        linked = {n["number"] for n in p["closingIssuesReferences"]["nodes"]}
        linked |= {int(n) for n in re.findall(r"#(\d+)", p["title"])}
        out.append({"number": p["number"], "title": p["title"], "createdAt": p["createdAt"],
                    "updatedAt": p["updatedAt"], "author": (p["author"] or {}).get("login", "ghost"),
                    "status": state, "why": why, "linked": sorted(linked)})
    return out


def collect_queue():
    q = graphql(QUEUE_Q)["mergeQueue"]
    return [{"position": e["position"], "state": e["state"], "enqueuedAt": e["enqueuedAt"],
             "number": e["pullRequest"]["number"], "title": e["pullRequest"]["title"]}
            for e in (q["entries"]["nodes"] if q else [])]


def collect_ci():
    runs = json.loads(gh("api", f"repos/{REPO}/actions/workflows/ci.yml/runs?branch=main&per_page=40"))
    runs = runs["workflow_runs"]
    done = [r for r in runs if r["status"] == "completed" and r["conclusion"] in ("success", "failure")]
    running = [r for r in runs if r["status"] != "completed"]
    pick = lambda r: r and {"conclusion": r["conclusion"], "sha": r["head_sha"], "url": r["html_url"],
                            "updatedAt": r["updated_at"], "status": r["status"]}
    return {"last": pick(done[0] if done else None), "running": len(running)}


def release_files():
    """Prefer a verified revision, with the public copies available during migration."""
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    import main_bundle
    try:
        files = main_bundle.current()
        if files is not None:
            return files
    except Exception:
        print("Could not read the main bundle, trying the compatibility links", file=sys.stderr)
    with tempfile.TemporaryDirectory() as d:
        main_bundle.gh("release", "download", "check-main", "--repo", REPO,
                       "--pattern", "sorries.json", "--pattern", "check.tar.gz", "--dir", d)
        with tarfile.open(os.path.join(d, "check.tar.gz")) as tar:
            files = {name: tar.extractfile(name).read() for name in ("decls.lock", "main.sha")}
            if "sorries.json" in tar.getnames():
                files["sorries.json"] = tar.extractfile("sorries.json").read()
            else:
                with open(os.path.join(d, "sorries.json"), "rb") as goals:
                    files["sorries.json"] = goals.read()
            return files


def collect_release(attempts=4):
    """Retry when a compatibility link is temporarily missing during an update."""
    for attempt in range(attempts):
        try:
            files = release_files()
            goals = json.loads(files["sorries.json"])
            decls = files["decls.lock"].decode()
            sha = files["main.sha"].decode().strip()
            break
        except (OSError, ValueError, EOFError, KeyError, tarfile.TarError, subprocess.SubprocessError):
            if attempt == attempts - 1:
                raise
            time.sleep(15)
    kinds = {}
    for line in decls.splitlines():
        parts = line.split("\t")
        if len(parts) >= 4:
            kinds[parts[1]] = kinds.get(parts[1], 0) + 1
    return {"goals": goals, "sha": sha, "kinds": kinds}


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], check=True, capture_output=True, text=True).stdout


def collect_code():
    """Lines of Lean on the first-parent history of HEAD, and per directory now."""
    log = git("log", "--first-parent", "--reverse", "--no-renames", "--format=@%H\t%cI",
              "--numstat", "HEAD", "--", "SectionConjecture", "SectionConjecture.lean")
    history, total = [], 0
    for line in log.splitlines():
        if line.startswith("@"):
            sha, when = line[1:].split("\t")
            history.append([when, total, sha[:7]])
        elif line.strip():
            a, d, path = line.split("\t", 2)
            if path.endswith(".lean") and a != "-":
                total += int(a) - int(d)
                history[-1][1] = total
    dirs, files = {}, 0
    for base, _, names in os.walk(os.path.join(ROOT, "SectionConjecture")):
        for n in names:
            if n.endswith(".lean"):
                rel = os.path.relpath(os.path.join(base, n), os.path.join(ROOT, "SectionConjecture"))
                top = rel.split(os.sep)[0].removesuffix(".lean") if os.sep in rel else "(top level)"
                with open(os.path.join(base, n), encoding="utf-8", errors="replace") as f:
                    dirs[top] = dirs.get(top, 0) + sum(1 for _ in f)
                files += 1
    head = git("log", "-1", "--format=%H\t%cI\t%s").strip().split("\t", 2)
    return {"history": history, "dirs": dirs, "files": files, "modules": module_phases(),
            "head": {"sha": head[0], "date": head[1], "subject": head[2]}}


IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(SectionConjecture[\w.]*)", re.M)


def module_phases():
    """main: the modules that the main theorem's file imports, even indirectly; a goal in one
    of them can block phase 1, wherever its file is. phase2_only: the modules that phase 2
    imports and the main theorem does not; their goals belong to phase 2, wherever their file
    is (standard results that phase 2 needs live in Standard/, for example)."""
    imports = {}
    for base, _, names in os.walk(os.path.join(ROOT, "SectionConjecture")):
        for n in names:
            if n.endswith(".lean"):
                path = os.path.join(base, n)
                module = os.path.relpath(path, ROOT)[:-5].replace(os.sep, ".")
                with open(path, encoding="utf-8", errors="replace") as f:
                    imports[module] = set(IMPORT.findall(f.read()))

    def closure(roots):
        seen, todo = set(), list(roots)
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo += imports.get(m, ())
        return seen

    if "SectionConjecture.Statement" not in imports:
        return {"main": [], "phase2_only": [], "inputs": {}}
    main = closure(["SectionConjecture.Statement"])
    phase2 = closure([m for m in imports if m.startswith(PHASE2_NS)])
    inputs = {root: sorted((closure([root]) & phase2) - main) for _, root in PHASE2_INPUTS if root in imports}
    return {"main": sorted(main), "phase2_only": sorted(phase2 - main), "inputs": inputs}


def doc_text(raw):
    return " ".join(line.strip() for line in raw.strip().splitlines())


def collect_inputs():
    """Fields of the input structures, with their docstrings (or the docstring of their type)."""
    text = {}
    for base, _, names in os.walk(os.path.join(ROOT, "SectionConjecture", "Inputs")):
        for n in names:
            if n.endswith(".lean"):
                path = os.path.join(base, n)
                text[os.path.relpath(path, ROOT)] = open(path, encoding="utf-8").read()
    docs, structs = {}, {}
    decl = re.compile(r"/--(.*?)-/\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?"
                      r"(?:def|structure|abbrev|class|theorem)\s+([\w.]+)", re.S)
    for path, src in text.items():
        for m in decl.finditer(src):
            docs[m.group(2).split(".")[-1]] = doc_text(m.group(1))
        for m in re.finditer(r"^structure (\w+) : Prop where\n(.*?)(?=^\S|\Z)", src, re.S | re.M):
            fields, pending = [], None
            body = m.group(2)
            for fm in re.finditer(r"(/--(.*?)-/\s*)?^  (\w+) : ([^\n]+)", body, re.S | re.M):
                fields.append({"name": fm.group(3), "type": fm.group(4).strip(),
                               "doc": doc_text(fm.group(2)) if fm.group(2) else ""})
            structs[m.group(1)] = {"file": path, "fields": fields, "doc": docs.get(m.group(1), "")}
    for s in structs.values():
        for f in s["fields"]:
            short = f["type"].split(".")[-1]
            if not f["doc"]:
                f["doc"] = docs.get(short, "")
            if short in structs:
                f["expands"] = short
    return structs


def collect_assumptions():
    """Which input structures `section_conjecture` takes as hypotheses, and for the others,
    the theorem that proves them (`theorem name : Structure`)."""
    stmt = open(os.path.join(ROOT, "SectionConjecture", "Statement.lean"), encoding="utf-8").read()
    m = re.search(r"theorem section_conjecture\b(.*?):=", stmt, re.S)
    if not m:
        raise ValueError("no section_conjecture in Statement.lean")
    hyps = re.findall(r"\(\s*\w+\s*:\s*([\w.]+)\s*\)", m.group(1))
    proved_by = {}
    thm = re.compile(r"^(?:@\[[^\]]*\]\s*)?theorem\s+([\w.]+)\s*:\s*([\w.]+)\s*(?::=|where)", re.M)
    for base, _, names in os.walk(os.path.join(ROOT, "SectionConjecture")):
        for n in names:
            if not n.endswith(".lean"):
                continue
            path = os.path.join(base, n)
            src = open(path, encoding="utf-8", errors="replace").read()
            for t in thm.finditer(src):
                spaces = re.findall(r"^namespace\s+([\w.]+)", src[:t.start()], re.M)
                full = ".".join(spaces[-1:] + [t.group(1)])
                proved_by.setdefault(t.group(2).split(".")[-1], {
                    "name": full.removeprefix("SectionConjecture."), "file": os.path.relpath(path, ROOT),
                    "line": src[:t.start()].count("\n") + 1})
    hyps = [h.split(".")[-1] for h in hyps]
    return {"hypotheses": [h for h in hyps if h not in ("Type", "Sort", "Prop")], "proved_by": proved_by}


def collect_note():
    """status.md on the notes branch, with the time of its last commit; None if there is none."""
    try:
        meta = json.loads(gh("api", f"repos/{REPO}/contents/status.md?ref={NOTES_BRANCH}"))
    except subprocess.CalledProcessError as e:
        if "Not Found" in (e.stderr or "") or "404" in (e.stderr or ""):
            return None
        raise
    text = base64.b64decode(meta["content"]).decode("utf-8", errors="replace")
    commits = json.loads(gh("api", f"repos/{REPO}/commits?sha={NOTES_BRANCH}&path=status.md&per_page=1"))
    return {"text": text[:8000], "updatedAt": commits[0]["commit"]["committer"]["date"] if commits else None,
            "history": f"{GH}/commits/{NOTES_BRANCH}/status.md"}


def collect_errata():
    out, section = [], None
    for line in open(os.path.join(ROOT, "manuscript", "ERRATA.md"), encoding="utf-8"):
        if line.startswith("## "):
            section = line[3:].strip()
        elif line.startswith("### "):
            title = line[4:].strip()
            anchor = re.sub(r"[^\w\- ]", "", title.lower()).replace(" ", "-")
            out.append({"section": section, "title": title, "anchor": anchor})
    return out


def collect():
    data = {"repo": REPO, "generated": now_iso(), "errors": {}}
    for key, fn in [("tasks", collect_tasks), ("work_items", collect_work_items), ("projects", collect_projects),
                    ("issues", collect_issues), ("prs", collect_prs),
                    ("open_prs", collect_open_prs), ("queue", collect_queue), ("ci", collect_ci),
                    ("release", collect_release), ("code", collect_code),
                    ("inputs", collect_inputs), ("assumptions", collect_assumptions),
                    ("errata", collect_errata), ("note", collect_note)]:
        try:
            data[key] = fn()
        except Exception as e:  # one failing source must not take the page down
            data["errors"][key] = f"{type(e).__name__}: {e}"[:500]
            print(f"warning: {key}: {e}", file=sys.stderr)
    return data


# ---------------------------------------------------------------- helpers

def now_iso():
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def parse(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


def esc(s):
    return html.escape(str(s), quote=True)


def fmt(n):
    return f"{n:,}"


def ago(then, now):
    s = (now - then).total_seconds()
    if s < 90:
        return "just now"
    if s < 5400:
        return f"{round(s / 60)} min ago"
    if s < 129600:
        return f"{round(s / 3600)} h ago"
    return f"{round(s / 86400)} d ago"


def age(then, now):
    s = (now - then).total_seconds()
    return f"{max(1, round(s / 60))} min" if s < 5400 else (
        f"{round(s / 3600)} h" if s < 172800 else f"{round(s / 86400)} d")


def short_goal(name):
    return name.removeprefix("SectionConjecture.")


def is_phase2(path="", name="", labels=(), modules=None):
    """A goal in a module that the main theorem imports, even indirectly, is phase 1: it can
    block `section_conjecture`. Otherwise it is phase 2 if it is in Phase2/, labelled so, or in
    a module that only phase 2 imports. (Without the module graph: path and label only.)"""
    modules = modules or {}
    module = (path or "").removesuffix(".lean").replace("/", ".")
    if module in modules.get("main", ()):
        return False
    return ((path or "").startswith(PHASE2_DIR) or (name or "").startswith(PHASE2_NS)
            or PHASE2_LABEL in labels or module in modules.get("phase2_only", ()))


def area_of(path):
    if is_phase2(path):
        return PHASE2_LABEL
    for label, _, prefix in AREAS:
        if prefix and path.startswith(prefix):
            return label
    return "area:foundations"


def first_sentence(doc, limit=170):
    doc = re.sub(r"[*`]", "", " ".join(doc.split()))
    m = re.match(r"(.+?[.:])(\s|$)", doc)
    s = m.group(1) if m and len(m.group(1)) >= 25 else doc
    return s if len(s) <= limit else s[:limit - 1].rsplit(" ", 1)[0] + "…"


def step_value(events, t):
    """events: sorted [(time, value)]; the value at time t (0 before the first)."""
    v = 0
    for when, val in events:
        if when > t:
            break
        v = val
    return v


# ---------------------------------------------------------------- charts (inline SVG)

W, H = 560, 230
ML, MR, MT, MB = 44, 84, 14, 30


def nice_step(v, intervals=5):
    """The smallest step of the form 1, 2, 2.5 or 5 times a power of ten with which
    `intervals` steps reach v."""
    mag = 1
    while True:
        for m in (1, 2, 2.5, 5):
            step = m * mag
            if step * intervals >= v and (step >= 1 and float(step).is_integer()):
                return int(step)
        mag *= 10


def nice_max(v):
    step = nice_step(max(v, 1))
    return step * -(-max(v, 1) // step)


def y_ticks(top):
    step = nice_step(top)
    return list(range(0, top + 1, step))


def tick_label(v, top):
    if top >= 10000:
        return f"{v / 1000:g}K"
    return fmt(v)


def time_ticks(t0, t1):
    span = (t1 - t0).total_seconds() / 3600
    for hours in (1, 2, 3, 6, 12, 24, 48, 168, 336, 720):
        if span / hours <= 7:
            break
    step = dt.timedelta(hours=hours)
    start = t0.replace(minute=0, second=0, microsecond=0)
    if hours >= 24:
        start = start.replace(hour=0)
    while start < t0 or (hours < 24 and start.hour % hours):
        start += dt.timedelta(hours=1)
    out, t = [], start
    while t <= t1:
        label = t.strftime("%b %-d") if (hours >= 24 or t.hour == 0) else t.strftime("%H:%M")
        out.append((t, label))
        t += step
    return out


def tlabel(t):
    return t.strftime("%b %-d, %H:%M UTC")


def axes(t0, t1, top, sx, sy):
    parts = []
    for v in y_ticks(top):
        y = sy(v)
        cls = "base" if v == 0 else "grid"
        parts.append(f'<line class="{cls}" x1="{ML}" x2="{W - MR}" y1="{y:.1f}" y2="{y:.1f}"/>'
                     f'<text class="tick" x="{ML - 6}" y="{y + 4:.1f}" text-anchor="end">{tick_label(v, top)}</text>')
    for t, label in time_ticks(t0, t1):
        x = sx(t)
        parts.append(f'<text class="tick" x="{x:.1f}" y="{H - MB + 17}" text-anchor="middle">{esc(label)}</text>'
                     f'<line class="base" x1="{x:.1f}" x2="{x:.1f}" y1="{H - MB}" y2="{H - MB + 4}"/>')
    return "".join(parts)


def line_chart(series, t0, t1, title, unit):
    """series: [{name, cls, events: sorted [(time, value)]}], drawn as step lines on one axis."""
    t1 = max(t1, t0 + dt.timedelta(hours=1))
    top = nice_max(max([v for s in series for _, v in s["events"]] + [1]))
    span = (t1 - t0).total_seconds()
    sx = lambda t: ML + (W - ML - MR) * max(0.0, (t - t0).total_seconds()) / span
    sy = lambda v: MT + (H - MT - MB) * (1 - v / top)
    parts = [axes(t0, t1, top, sx, sy)]
    ends = []
    for s in series:
        ev = [(t, v) for t, v in s["events"] if t <= t1]
        if not ev:
            continue
        pts = [(sx(max(ev[0][0], t0)), sy(ev[0][1]))]
        for t, v in ev[1:]:
            x = sx(t)
            pts += [(x, pts[-1][1]), (x, sy(v))]
        pts.append((sx(t1), pts[-1][1]))
        d = "M" + " L".join(f"{x:.1f},{y:.1f}" for x, y in pts)
        if len(series) == 1:
            parts.append(f'<path class="wash {s["cls"]}" d="{d} L{pts[-1][0]:.1f},{sy(0):.1f} '
                         f'L{pts[0][0]:.1f},{sy(0):.1f} Z"/>')
        parts.append(f'<path class="line {s["cls"]}" d="{d}"/>')
        x, y = pts[-1]
        parts.append(f'<circle class="dot {s["cls"]}" cx="{x:.1f}" cy="{y:.1f}" r="4"/>')
        ends.append([y, ev[-1][1], s["name"]])
    ends.sort()
    for e in ends:
        e.append(e[0])  # where the line ends
    for i in range(1, len(ends)):  # keep end labels apart
        ends[i][0] = max(ends[i][0], ends[i - 1][0] + 16)
    for y, v, name, y_line in ends:
        label = f'<tspan class="endval">{fmt(v)}</tspan>'
        if len(series) > 1:
            label += f'<tspan class="endname"> {esc(name)}</tspan>'
        if abs(y - y_line) > 3:  # leader line from the end of the line to its moved label
            parts.append(f'<path class="leader" d="M{W - MR + 5},{y_line:.1f} L{W - MR + 8},{y:.1f}"/>')
        parts.append(f'<text x="{W - MR + 10}" y="{y + 4:.1f}">{label}</text>')
    # hover: values of every series at each change
    times = sorted({t for s in series for t, _ in s["events"] if t0 <= t <= t1} | {t1})
    hover = [[round(sx(t), 1), tlabel(t), [step_value(s["events"], t) for s in series]] for t in times]
    meta = {"names": [s["name"] for s in series], "cls": [s["cls"] for s in series],
            "points": hover, "unit": unit, "top": MT, "bottom": H - MB}
    return (f'<svg class="chart" viewBox="0 0 {W} {H}" role="img" aria-label="{esc(title)}" '
            f'data-hover="{esc(json.dumps(meta))}">' + "".join(parts) +
            f'<line class="crosshair" x1="0" x2="0" y1="{MT}" y2="{H - MB}" visibility="hidden"/></svg>')


def bucket_size(span_hours):
    for h in (1, 2, 3, 6, 12, 24, 48, 168):
        if span_hours / h <= 40:
            return h
    return 168


def column_chart(times, t0, t1, title, unit):
    """Counts of events (times) per bucket between t0 and t1."""
    hours = bucket_size(max(1, (t1 - t0).total_seconds() / 3600))
    step = dt.timedelta(hours=hours)
    start = t0.replace(minute=0, second=0, microsecond=0)
    if hours >= 24:
        start = start.replace(hour=0)
    buckets = []
    b = start
    while b <= t1:
        buckets.append([b, 0])
        b += step
    for t in times:
        i = int((t - start) / step)
        if 0 <= i < len(buckets):
            buckets[i][1] += 1
    top = nice_max(max([c for _, c in buckets] + [1]))
    t_end = buckets[-1][0] + step
    span = (t_end - start).total_seconds()
    sx = lambda t: ML + (W - ML - MR) * (t - start).total_seconds() / span
    sy = lambda v: MT + (H - MT - MB) * (1 - v / top)
    slot = (W - ML - MR) / len(buckets)
    bw = min(24, max(2, slot - 2))
    parts = [axes(start, t_end, top, sx, sy)]
    per = "hour" if hours == 1 else (f"{hours} hours" if hours < 24 else ("day" if hours == 24 else f"{hours // 24} days"))
    for b, c in buckets:
        x = sx(b) + (slot - bw) / 2
        y0, y1 = sy(0), sy(c)
        tip = f"{fmt(c)} {unit}|{tlabel(b)} + {per}"
        if c:
            r = min(4, bw / 2, y0 - y1)
            parts.append(f'<path class="bar s1" d="M{x:.1f},{y0:.1f} V{y1 + r:.1f} Q{x:.1f},{y1:.1f} {x + r:.1f},{y1:.1f} '
                         f'H{x + bw - r:.1f} Q{x + bw:.1f},{y1:.1f} {x + bw:.1f},{y1 + r:.1f} V{y0:.1f} Z"/>')
        parts.append(f'<rect class="hit" x="{sx(b):.1f}" y="{MT}" width="{slot:.1f}" height="{H - MT - MB}" '
                     f'tabindex="0" data-tip="{esc(tip)}"/>')
    return (f'<svg class="chart" viewBox="0 0 {W} {H}" role="img" aria-label="{esc(title)}">' +
            "".join(parts) + "</svg>"), buckets, per


def md_inline(text):
    """Escaped text with `code`, **bold**, *italics*, [links](https://...) and #123."""
    t = esc(text)
    t = re.sub(r"`([^`]+)`", r"<code>\1</code>", t)
    t = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", t)
    t = re.sub(r"(?<![\w*])\*([^*\s][^*]*?)\*(?![\w*])", r"<i>\1</i>", t)
    t = re.sub(r"\[([^\]]+)\]\((https://[^\s)]+)\)", r'<a href="\2">\1</a>', t)
    return re.sub(r"(?<![\w/&#;])#(\d+)\b", lambda m: f'<a href="{GH}/issues/{m.group(1)}">#{m.group(1)}</a>', t)


def md_blocks(text):
    """Paragraphs and bullet lists; nothing else is interpreted."""
    out = []
    for block in re.split(r"\n\s*\n", text.strip()):
        lines = [l.rstrip() for l in block.splitlines() if l.strip()]
        if lines and all(re.match(r"\s*[-*] ", l) or l.startswith("  ") for l in lines):
            items, cur = [], []
            for l in lines:
                if re.match(r"\s*[-*] ", l):
                    if cur:
                        items.append(" ".join(cur))
                    cur = [re.sub(r"^\s*[-*] ", "", l)]
                else:
                    cur.append(l.strip())
            items.append(" ".join(cur))
            out.append("<ul>" + "".join(f"<li>{md_inline(i)}</li>" for i in items) + "</ul>")
        elif lines:
            out.append(f"<p>{md_inline(' '.join(l.lstrip('# ').strip() for l in lines))}</p>")
    return "".join(out)


def table_view(headers, rows):
    head = "".join(f"<th>{esc(h)}</th>" for h in headers)
    body = "".join("<tr>" + "".join(f"<td>{esc(c)}</td>" for c in r) + "</tr>" for r in rows)
    return (f'<details class="tableview"><summary>Show the data</summary>'
            f'<div class="scroll"><table><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table></div></details>')


# ---------------------------------------------------------------- page

def render(data):
    now = parse(data["generated"])
    all_tasks = data.get("tasks") or []
    # goals only: work items and projects have no sorry of their own
    tasks = [t for t in all_tasks if not {"work-item", "project"} & set(t["labels"])]
    projects = data.get("projects") or []  # shared plans (label `project`)
    is_project = {p["number"] for p in projects}
    work = data.get("work_items")
    if work is None:  # fall back to the task issues, without what each item waits for
        work = [{**t, "waits": None} for t in all_tasks if "work-item" in t["labels"]]
    work = [w for w in work if "project" not in w["labels"] and w["number"] not in is_project]
    part_of = {}  # issue -> the open plan it belongs to
    for p in projects:
        for q in (p["parts"] if p["state"] == "OPEN" else []):
            part_of.setdefault(q["number"], p["number"])

    def project_chip(n):
        return (f' <a class="chip" href="{GH}/issues/{part_of[n]}" title="part of plan #{part_of[n]}">'
                f'plan #{part_of[n]}</a>' if n in part_of else "")
    rel = data.get("release") or {}
    goals = rel.get("goals")
    open_tasks = {t["goal"]: t for t in tasks if t["state"] == "OPEN" and t["goal"]}
    by_number = {t["number"]: t for t in tasks}
    if goals is None:  # fall back to the issues
        goals = [{"name": t["goal"], "file": t["file"] or "?", "line": 0, "doc": "", "kind": "theorem"}
                 for t in open_tasks.values()]
    prs = data.get("prs") or []
    open_prs = data.get("open_prs") or []
    pr_for_goal = {}
    for p in open_prs:
        for n in p["linked"]:
            if n in by_number and by_number[n]["goal"]:
                pr_for_goal.setdefault(by_number[n]["goal"], []).append(p)

    # goals
    rows = []
    for g in goals:
        t = open_tasks.get(g["name"])
        labels = set(t["labels"]) if t else set()
        rows.append({"g": g, "t": t, "labels": labels, "area": area_of(g["file"]),
                     "prs": pr_for_goal.get(g["name"], [])})
    rows.sort(key=lambda r: ("priority" not in r["labels"], r["area"], r["g"]["file"], r["g"]["line"]))
    all_rows = rows
    mod_data = (data.get("code") or {}).get("modules") or {}
    mods = {k: frozenset(v) for k, v in mod_data.items() if isinstance(v, list)}
    input_mods = {root: frozenset(v) for root, v in (mod_data.get("inputs") or {}).items()}
    # CI marks the goals that the main theorem uses, transitively (scripts/Check.lean, item 5). With
    # these marks, phase 1 is exactly those goals; without them, every goal in a file it imports.
    needed_mode = any("needed" in g for g in goals)
    for r in rows:
        if needed_mode and r["g"].get("needed"):
            continue
        if is_phase2(r["g"]["file"], r["g"]["name"], r["labels"], mods):
            r["area"] = PHASE2_LABEL
    rows2 = [r for r in rows if r["area"] == PHASE2_LABEL]
    rows = [r for r in rows if r not in rows2]  # phase 1 from here on, unless it says otherwise
    unused = [r for r in rows if needed_mode and not r["g"].get("needed")]
    rows = [r for r in rows if r not in unused]
    tasks2 = [t for t in tasks if is_phase2(t["file"], t["goal"], t["labels"], mods)]
    tasks = [t for t in tasks if t not in tasks2]

    def counts(rows):
        claimed = sum(bool(r["t"] and r["t"]["holders"]) for r in rows)
        reserved = sum("reserved" in r["labels"] and not (r["t"] and r["t"]["holders"]) for r in rows)
        return claimed, len(rows) - claimed - reserved, reserved

    n_open = len(rows)
    n_large = sum("needs-decomposition" in r["labels"] for r in rows)
    n_claimed, n_available, n_reserved = counts(rows)

    # timelines from the task issues (phase 1)
    events = sorted([(parse(t["createdAt"]), +1) for t in tasks] +
                    [(parse(t["closedAt"]), -1) for t in tasks if t["closedAt"]])
    open_ev, created_ev, closed_ev = [], [], []
    o = c = k = 0
    for when, d in events:
        o += d
        if d > 0:
            c += 1
            created_ev.append((when, c))
        else:
            k += 1
            closed_ev.append((when, k))
        open_ev.append((when, o))
    t_start = events[0][0] if events else now - dt.timedelta(days=1)
    day_ago = now - dt.timedelta(days=1)
    closed_total = k
    closed_24 = sum(1 for t in tasks if t["closedAt"] and parse(t["closedAt"]) > day_ago)
    created_24 = sum(1 for t in tasks if parse(t["createdAt"]) > day_ago)
    open_then = step_value(open_ev, day_ago) if events and t_start < day_ago else None

    merged = sorted((p for p in prs if p["mergedAt"]), key=lambda p: p["mergedAt"])
    merged_24 = sum(1 for p in merged if parse(p["mergedAt"]) > day_ago)
    week_ago = now - dt.timedelta(days=7)
    active, shown = {}, {}  # by lowercased login: claim labels are lowercase, authors are not

    def person(login):
        shown.setdefault(login.lower(), login)
        return active.setdefault(login.lower(), {"merged": 0, "claims": 0})

    for p in merged:
        if parse(p["mergedAt"]) > week_ago:
            person(p["author"])["merged"] += 1
    for p in open_prs:
        v = person(p["author"])
        v["open"] = v.get("open", 0) + 1
    for r in all_rows:
        for h in (r["t"]["holders"] if r["t"] else []):
            person(h)["claims"] += 1
    for w in work:
        for h in (w["holders"] if w["state"] == "OPEN" else []):
            person(h)["claims"] += 1

    code = data.get("code") or {}
    lean_lines = code["history"][-1][1] if code.get("history") else sum(code.get("dirs", {}).values())
    kinds = rel.get("kinds", {})
    n_decls = sum(kinds.values())

    # health
    ci = data.get("ci") or {}
    last = ci.get("last")
    issues = data.get("issues") or []
    attention = {l: [i for i in issues if l in i["labels"]] for l in ATTENTION}
    queue = data.get("queue") or []
    awaiting = [p for p in open_prs if p["status"] == "review"]

    def status(kind, label, detail, href=None):
        icon = {"good": "✓", "warning": "!", "serious": "!", "critical": "✕", "neutral": "·"}[kind]
        inner = (f'<span class="sicon {kind}" aria-hidden="true">{icon}</span>'
                 f'<span><b>{esc(label)}</b><br><span class="muted">{detail}</span></span>')
        return f'<a class="status" href="{esc(href)}">{inner}</a>' if href else f'<div class="status">{inner}</div>'

    health = []
    broken = attention["main-broken"]
    if broken:
        health.append(status("critical", "main is broken", f"fix first: #{broken[0]['number']}",
                             f"{GH}/issues/{broken[0]['number']}"))
    elif last:
        ok = last["conclusion"] == "success"
        when = f'<time data-time="{esc(last["updatedAt"])}">{ago(parse(last["updatedAt"]), now)}</time>'
        extra = f" · {ci['running']} run{'s' if ci['running'] != 1 else ''} going" if ci.get("running") else ""
        health.append(status("good" if ok else "critical", "CI on main " + ("passes" if ok else "fails"),
                             f"{last['sha'][:7]}, {when}{extra}", last["url"]))
    else:
        health.append(status("neutral", "CI on main", "no finished run found", f"{GH}/actions/workflows/ci.yml"))
    errors = data.get("errors") or {}

    def known(key, label, href, tile):
        """The tile, or a neutral one if its source could not be read."""
        return status("neutral", label, "could not be read", href) if key in errors else tile

    health.append(known("queue", "Merge queue", f"{GH}/queue/main", status(
        "neutral" if queue else "good", f"Merge queue: {len(queue)}",
        "pull requests being merged" if queue else "empty", f"{GH}/queue/main")))
    health.append(known("open_prs", "Awaiting review", f"{GH}/pulls", status(
        "warning" if awaiting else "good", f"Awaiting review: {len(awaiting)}",
        "see REVIEWING.md" if awaiting else "nothing waiting", f"{GH}/blob/main/REVIEWING.md")))
    math = attention["statement"] + attention["math-issue"]
    math_q = f"{GH}/issues?q=is%3Aissue+is%3Aopen+label%3Astatement%2Cmath-issue"
    health.append(known("issues", "Open math reports", math_q, status(
        "serious" if math else "good", f"Open math reports: {len(math)}",
        "false statements or manuscript errors" if math else "none open", math_q)))
    infra = attention["infra"]
    infra_q = f"{GH}/issues?q=is%3Aissue+is%3Aopen+label%3Ainfra"
    health.append(known("issues", "Infra issues", infra_q, status(
        "warning" if infra else "good", f"Infra issues: {len(infra)}",
        "build, cache or CI" if infra else "none open", infra_q)))

    # hero
    if needed_mode:  # the history counts every goal in the imported files: no comparable net change
        delta = f'<span class="delta">{created_24} goals opened, {closed_24} closed in 24 h</span>'
    elif open_then is not None:
        d = n_open - open_then
        delta = f'{"+" if d > 0 else ""}{d} in 24 h' if d else "unchanged in 24 h"
        delta = f'<span class="delta">{esc(delta)} ({created_24} new, {closed_24} closed)</span>'
    else:
        delta = f'<span class="delta">{created_24} new, {closed_24} closed since tracking began</span>'
    spark = ""
    if open_ev:
        spark = line_chart([{"name": "open goals", "cls": "s1", "events": open_ev}], t_start, now,
                           "Open goals over time", "open goals")
    hero_bar = segbar([("claimed", n_claimed, "s1"), ("available", n_available, "s3"),
                       ("reserved", n_reserved, "s7")], n_open)

    tiles = [
        tile("Phase 1 goals closed", fmt(closed_total), f"+{closed_24} in 24 h" if closed_24 else "none in 24 h",
             "good" if closed_24 else ""),
        tile("Pull requests merged", fmt(len(merged)), f"+{merged_24} in 24 h" if merged_24 else "none in 24 h",
             "good" if merged_24 else ""),
        tile("Active contributors", fmt(len(active)), "last 7 days: merged, claimed or open PR", ""),
        tile("Lean", f"{fmt(lean_lines)} lines",
             f"{fmt(n_decls)} declarations · {fmt(code.get('files', 0))} files" if n_decls else
             f"{fmt(code.get('files', 0))} files", ""),
    ]

    # charts
    burn = line_chart([{"name": "opened", "cls": "s2", "events": created_ev},
                       {"name": "closed", "cls": "s1", "events": closed_ev}], t_start, now,
                      "Goals opened and closed, cumulative", "goals") if events else ""
    merged_times = [parse(p["mergedAt"]) for p in merged]
    m_start = merged_times[0] if merged_times else now - dt.timedelta(days=1)
    cols, buckets, per = column_chart(merged_times, max(m_start, now - dt.timedelta(days=60)), now,
                                      "Merged pull requests", "merged")
    hist = code.get("history") or []
    lines_ev = [(parse(w), v) for w, v, _ in hist]
    l_start = lines_ev[0][0] if lines_ev else now - dt.timedelta(days=1)
    lines_chart = line_chart([{"name": "lines", "cls": "s1", "events": lines_ev}], l_start, now,
                             "Lines of Lean", "lines") if lines_ev else ""

    charts = [
        card("Open goals over time", "Phase 1, every goal in the files that the main theorem imports. "
             "Each goal is a declaration on main whose proof uses sorry. "
             "Splitting a large goal into smaller lemmas raises the count; that is progress too.",
             spark, table_view(["time (UTC)", "open goals"], [[tlabel(t), v] for t, v in open_ev[-200:]])),
        card("Goals opened and closed", "Phase 1, cumulative. The gap between the lines is the number of open goals.",
             burn, table_view(["time (UTC)", "opened", "closed"],
                               [[tlabel(t), step_value(created_ev, t), step_value(closed_ev, t)]
                                for t in sorted({t for t, _ in events})][-200:])),
        card("Merged pull requests", f"Per {per}.",
             cols, table_view([f"{per} starting (UTC)", "merged"], [[tlabel(b), c] for b, c in buckets if c])),
        card("Lines of Lean", "In SectionConjecture/, after each commit on main.",
             lines_chart, table_view(["commit", "time (UTC)", "lines"], [[s, tlabel(parse(w)), v] for w, v, s in hist[-200:]])),
    ]

    # goals tables
    def goal_table(rows, table_id, empty):
        trs = []
        for r in rows:
            g, t = r["g"], r["t"]
            name = short_goal(g["name"])
            issue = f'<a href="{GH}/issues/{t["number"]}">#{t["number"]}</a>' if t else '<span class="muted">pending</span>'
            chips = []
            if "needs-decomposition" in r["labels"]:
                chips.append('<span class="chip">large</span>')
            if "standard-result" in r["labels"]:
                chips.append('<span class="chip">standard result</span>')
            if g.get("kind") == "definition":
                chips.append('<span class="chip">definition</span>')
            if t and t["number"] in part_of:
                chips.append(project_chip(t["number"]).strip())
            if t and t["holders"]:
                who = ", ".join(f'<a href="https://github.com/{esc(h)}">{esc(h)}</a>' for h in t["holders"])
                st = f'<span class="pip s1"></span>claimed by {who}'
            elif "reserved" in r["labels"]:
                st = '<span class="pip s7"></span>reserved'
            else:
                st = '<span class="pip s3"></span>available'
            prl = " ".join(f'<a href="{GH}/pull/{p["number"]}" title="{esc(p["why"])}">#{p["number"]}</a>'
                           f'<span class="muted"> {esc(p["status"])}</span>' for p in r["prs"]) or '<span class="muted">—</span>'
            where = f'{GH}/blob/main/{g["file"]}' + (f'#L{g["line"]}' if g.get("line") else "")
            doc = first_sentence(g.get("doc") or "")
            trs.append(
                f'<tr data-area="{esc(r["area"])}"><td><code class="goal">{esc(name)}</code> {"".join(chips)}'
                f'{f"<div class=desc>{esc(doc)}</div>" if doc else ""}</td>'
                f'<td><a href="{esc(where)}">{esc(g["file"].removeprefix("SectionConjecture/"))}</a></td>'
                f'<td>{st}</td><td class="num">{issue}</td><td>{prl}</td>'
                f'<td class="num">{age(parse(t["createdAt"]), now) if t else ""}</td></tr>')
        return (f'<div class="scroll"><table class="goals" id="{table_id}"><thead><tr><th>Goal</th><th>File</th>'
                f'<th>Status</th><th class="num">Issue</th><th>Pull request</th><th class="num">Age</th></tr></thead>'
                f'<tbody>{"".join(trs)}</tbody></table></div>' if trs else empty)

    goals_html = goal_table(rows, "goals1", '<p class="done">No open phase-1 goals on main.</p>')
    if unused:
        goals_html += (f'<details class="more"><summary>{len(unused)} more open goal{"s" if len(unused) != 1 else ""} '
                       f'in files that the main theorem imports, but doesn\'t use</summary>'
                       f'<p class="sub">Not needed for phase 1 as the proof stands; '
                       f'a change of the proof could need them again.</p>'
                       + goal_table(unused, "goals1-unused", "") + '</details>')
    n2_claimed, n2_available, n2_reserved = counts(rows2)
    n2_closed = sum(1 for t in tasks2 if t["state"] == "CLOSED")
    # shared plans (label `project`): the parts of a large result, each claimed on its own
    proj_open = [p for p in projects if p["state"] == "OPEN"]
    proj_done = sum(p["state"] == "CLOSED" for p in projects)
    proj_trs = []
    for p in proj_open:
        c, n = p["closed_parts"], p["n_parts"]
        prog = (f'<div class="pmeter"><div class="meter" role="img" aria-label="{c} of {n} parts closed">'
                f'<span style="width:{100 * c / n:.1f}%"></span></div><span class="anum"><b>{c}</b> of {n} '
                f'part{"s" if n != 1 else ""} closed</span></div>' if n else '<span class="muted">no parts yet</span>')
        held, free = {}, []
        for q in p["parts"]:
            if q["state"] != "OPEN":
                continue
            for h in q["holders"]:
                held.setdefault(h.lower(), (h, []))[1].append(q["number"])
            if not q["holders"]:
                free.append(q["number"])
        refs = lambda ns: ", ".join(f'<a href="{GH}/issues/{m}">#{m}</a>' for m in ns)
        who = [f'<li><span class="pip s1"></span><a href="https://github.com/{esc(h)}">{esc(h)}</a> '
               f'<span class="muted">{refs(ns)}</span></li>' for h, ns in sorted(held.values(), key=lambda v: v[0].lower())]
        if free:
            who.append(f'<li><span class="pip s3"></span>not claimed <span class="muted">{refs(free)}</span></li>')
        title = re.sub(r"^(Plan|Project):\s*", "", p["title"])
        chip = ' <span class="chip">phase 2</span>' if PHASE2_LABEL in p["labels"] else ""
        proj_trs.append(
            f'<tr><td class="num"><a href="{GH}/issues/{p["number"]}">#{p["number"]}</a></td>'
            f'<td>{esc(title[:1].upper() + title[1:])}{chip}</td><td>{prog}</td>'
            f'<td><ul class="held">{"".join(who) or "<li class=muted>none open</li>"}</ul></td>'
            f'<td class="num">{age(parse(p["createdAt"]), now)}</td></tr>')
    proj_html = (
        f'<section class="card" id="plans" style="margin-top:14px"><h2>Shared plans for large results '
        f'({len(proj_open)} open)</h2>'
        f'<p class="sub">A plan collects the parts of a large result: goals and work items, which are claimed '
        f'one by one like any other and carry the plan\'s number in the tables above and below. '
        f'Progress counts closed parts out of all parts so far. Parts are added as the work '
        f'goes on. {proj_done} finished so far.</p>'
        + (f'<div class="scroll"><table class="goals" id="plans-table"><thead><tr><th class="num">Issue</th>'
           f'<th>Plan</th><th>Progress</th><th>Open parts, by who holds them</th><th class="num">Age</th></tr>'
           f'</thead><tbody>{"".join(proj_trs)}</tbody></table></div>' if proj_trs else
           '<p class="done">No open plans.</p>') + '</section>'
    ) if projects else ""

    # work items: definitions and statements to write, which have no sorry on main yet
    work_open = [w for w in work if w["state"] == "OPEN"]
    work_done = sum(1 for w in work if w["state"] == "CLOSED")
    n_work1 = sum(PHASE2_LABEL not in w["labels"] for w in work_open)

    def work_status(w):
        if w["holders"]:
            return "claimed"
        blocked = w["waits"] if w["waits"] is not None else "blocked" in w["labels"]
        if blocked:
            return "blocked"
        return "reserved" if "reserved" in w["labels"] else "available"

    pr_for_issue = {}
    for p in open_prs:
        for n in p["linked"]:
            pr_for_issue.setdefault(n, []).append(p)
    work_colors = {"claimed": "s1", "available": "s3", "blocked": "s2", "reserved": "s7"}
    work_counts = dict.fromkeys(work_colors, 0)
    work_trs = []
    for w in work_open:
        st = work_status(w)
        work_counts[st] += 1
        if st == "claimed":
            who = ", ".join(f'<a href="https://github.com/{esc(h)}">{esc(h)}</a>' for h in w["holders"])
            cell = f'claimed by {who}'
        elif st == "blocked":
            waits = ", ".join(f'<a href="{GH}/issues/{n}">#{n}</a>' for n in w["waits"] or [])
            cell = f"waits for {waits}" if waits else "blocked"
        else:
            cell = st
        cell = f'<span class="pip {work_colors[st]}"></span>{cell}'
        chip = (' <span class="chip">phase 2</span>' if PHASE2_LABEL in w["labels"] else "") + project_chip(w["number"])
        prl = " ".join(f'<a href="{GH}/pull/{p["number"]}" title="{esc(p["why"])}">#{p["number"]}</a>'
                       f'<span class="muted"> {esc(p["status"])}</span>'
                       for p in pr_for_issue.get(w["number"], [])) or '<span class="muted">—</span>'
        work_trs.append(
            f'<tr><td class="num"><a href="{GH}/issues/{w["number"]}">#{w["number"]}</a></td>'
            f'<td>{esc(w["title"])}{chip}</td><td>{cell}</td><td>{prl}</td>'
            f'<td class="num">{age(parse(w["createdAt"]), now)}</td></tr>')
    work_html = (
        f'<section class="card" id="work-items" style="margin-top:14px"><h2>Work items: definitions and '
        f'statements to write ({len(work_open)} open)</h2>'
        f'<p class="sub">Each asks for a definition or a statement that main doesn\'t have yet, so there is no '
        f'sorry to count and it is not among the goals above. Claim an available item like a goal. '
        f'Blocked items wait for the issues listed. Reserved items stay on hold until a maintainer '
        f'lifts the reservation. {work_done} done so far.</p>'
        + segbar([(s, work_counts[s], color) for s, color in work_colors.items()], len(work_open))
        + (f'<div class="scroll"><table class="goals" id="work"><thead><tr><th class="num">Issue</th>'
           f'<th>Item</th><th>Status</th><th>Pull request</th><th class="num">Age</th></tr></thead>'
           f'<tbody>{"".join(work_trs)}</tbody></table></div>' if work_trs else
           '<p class="done">No open work items.</p>') + '</section>'
    ) if work else ""

    phase2_doc = (f' (<a href="{GH}/blob/main/blueprint/Phase2.md">blueprint/Phase2.md</a>)'
                  if os.path.exists(os.path.join(ROOT, "blueprint", "Phase2.md")) else "")
    # phase 2, grouped by the input each goal leads to (the module proving it imports the file)
    def input_of(path):
        module = (path or "").removesuffix(".lean").replace("/", ".")
        hits = [label for label, root in PHASE2_INPUTS if module in input_mods.get(root, ())]
        return hits[0] if len(hits) == 1 else "Used by both inputs" if hits else "Not used by either input yet"

    groups2 = []
    if input_mods:
        order = [label for label, root in PHASE2_INPUTS if root in input_mods]
        order += ["Used by both inputs", "Not used by either input yet"]
        for i, label in enumerate(order):
            grows = [r for r in rows2 if input_of(r["g"]["file"]) == label]
            gclosed = sum(1 for t in tasks2 if t["state"] == "CLOSED" and input_of(t["file"]) == label)
            if not grows and (label not in dict(PHASE2_INPUTS) or not gclosed):
                continue
            gclaimed = counts(grows)[0]
            glarge = sum("needs-decomposition" in r["labels"] for r in grows)
            summary = (f'{len(grows)} open, {gclaimed} claimed, {glarge} large; {gclosed} closed so far.'
                       if grows else f'No open goals; {gclosed} closed.')
            groups2.append(f'<h3 style="margin-top:14px">{esc(label)}</h3><p class="sub">{summary}</p>'
                           + goal_table(grows, f"goals2-{i}", ""))
    phase2_html = (
        f'<section class="card" style="margin-top:14px"><h2>Phase 2: proofs of the inputs ({len(rows2)} open)</h2>'
        f'<p class="sub">Phase 1 assumes the inputs listed under "What the final theorem assumes". Phase 2 proves '
        f'them{phase2_doc}. Its goals are those in <code>SectionConjecture/Phase2/</code> and in files that only '
        f'phase 2 uses, such as standard results it needs. They do not count toward phase 1, whose goals come '
        f'first. {n2_closed} closed so far.'
        + (' Below, each goal is listed under the input whose proof imports its file.' if groups2 else '') + '</p>'
        + segbar([("claimed", n2_claimed, "s1"), ("available", n2_available, "s3"),
                  ("reserved", n2_reserved, "s7")], len(rows2))
        + ("".join(groups2) if groups2 else
           goal_table(rows2, "goals2", '<p class="muted">No phase-2 goals on main yet.</p>')) + '</section>'
    ) if rows2 or tasks2 else ""

    # areas
    area_rows = []
    for label, title, _ in AREAS:
        op = sum(r["area"] == label for r in rows)
        cl = sum(1 for t in tasks if t["state"] == "CLOSED" and label in t["labels"])
        if not op and not cl:
            continue
        total = op + cl
        pct = 100 * cl / total if total else 0
        area_rows.append(
            f'<div class="arow"><div class="aname">{esc(title)}</div>'
            f'<div class="meter" role="img" aria-label="{cl} closed, {op} open"><span style="width:{pct:.1f}%"></span></div>'
            f'<div class="anum"><b>{op}</b> open · {cl} closed</div></div>')
    areas_html = "".join(area_rows) + (
        '<p class="note">Closed counts every goal whose sorry is gone from main, '
        'whether it was proved or reduced to smaller goals.</p>')

    # people
    ppl = sorted(active.items(), key=lambda kv: (-kv[1]["merged"], -kv[1]["claims"], kv[0].lower()))
    people_html = "".join(
        f'<li><a href="https://github.com/{esc(shown[login])}">{esc(shown[login])}</a> <span class="muted">'
        + " · ".join(x for x in [f'{v["merged"]} merged' if v["merged"] else "",
                                 f'{v["claims"]} claimed' if v["claims"] else "",
                                 f'{v.get("open", 0)} open PR{"s" if v.get("open", 0) != 1 else ""}'
                                 if v.get("open") else ""] if x)
        + "</span></li>" for login, v in ppl) or "<li class='muted'>nobody yet</li>"

    # pull requests
    order = {"queued": 0, "ready": 1, "review": 2, "building": 3, "failing": 4, "conflict": 5, "draft": 6}
    kind = {"queued": "s1", "ready": "s1", "review": "warning", "building": "neutral", "failing": "critical",
            "conflict": "critical", "draft": "neutral"}
    open_rows = "".join(
        f'<li><span class="pip {kind[p["status"]]}"></span><a href="{GH}/pull/{p["number"]}">#{p["number"]}</a> '
        f'{esc(p["title"])} <span class="muted">· {esc(p["author"])} · {esc(p["why"])} · '
        f'{age(parse(p["createdAt"]), now)}</span></li>'
        for p in sorted(open_prs, key=lambda p: (order[p["status"]], p["number"]))) or "<li class='muted'>none</li>"
    recent = "".join(
        f'<li><a href="{GH}/pull/{p["number"]}">#{p["number"]}</a> {esc(p["title"])} <span class="muted">· '
        f'{esc(p["author"])} · <time data-time="{esc(p["mergedAt"])}">{ago(parse(p["mergedAt"]), now)}</time></span></li>'
        for p in reversed(merged[-10:])) or "<li class='muted'>none</li>"

    # inputs
    structs = data.get("inputs") or {}

    def fields_html(sname, depth=0):
        s = structs.get(sname)
        if not s:
            return ""
        items = []
        for f in s["fields"]:
            sub = fields_html(f["expands"], depth + 1) if f.get("expands") and depth < 2 else ""
            items.append(f'<li><code class="goal">{esc(f["name"])}</code> <code class="muted">: {esc(f["type"])}</code>'
                         f'<div class="desc">{esc(first_sentence(f["doc"], 260))}</div>{sub}</li>')
        return f'<ul class="fields">{"".join(items)}</ul>'

    inputs_html = ""
    assumptions = data.get("assumptions") or {}
    hyps = assumptions.get("hypotheses")
    who = {"OpenAIInputs": "Results of openai/math that are not formalized in Lean",
           "ClassicalInputs": "Well-known mathematics with no usable Lean proof in any dependency"}
    names = list(dict.fromkeys([*(h for h in (hyps or []) if h in structs), *who]))
    for sname in names:
        if sname not in structs:
            continue
        link = f'<a href="{GH}/blob/main/{esc(structs[sname]["file"])}"><code>{sname}</code></a>'
        prover = (assumptions.get("proved_by") or {}).get(sname)
        if hyps is None or sname in hyps:
            inputs_html += (f'<div class="inputs"><h3>{link}</h3><p class="sub">'
                            f'{esc(who.get(sname, "A hypothesis of section_conjecture"))}.</p>{fields_html(sname)}</div>')
        elif prover:
            where = f'{GH}/blob/main/{esc(prover["file"])}#L{prover["line"]}'
            inputs_html += (f'<div class="inputs"><h3>{link} <span class="proved"><span class="sicon good" '
                            f'aria-hidden="true">✓</span>proved</span></h3><p class="sub">No longer assumed: '
                            f'<a href="{where}"><code>{esc(prover["name"])}</code></a> proves every field, and '
                            f'the main theorem uses that proof.</p>{fields_html(sname)}</div>')
    errata = data.get("errata") or []
    errata_html = "".join(
        f'<li><a href="{GH}/blob/main/manuscript/ERRATA.md#{esc(e["anchor"])}">{esc(e["title"])}</a>'
        f' <span class="muted">({esc(e["section"])})</span></li>' for e in errata) or "<li class='muted'>none known</li>"
    others = [i for i in issues if set(i["labels"]) & {"statement", "math-issue", "question", "infra"}]
    others_html = "".join(
        f'<li><a href="{GH}/issues/{i["number"]}">#{i["number"]}</a> {esc(i["title"])} '
        f'<span class="muted">· {esc(i["author"])} · {age(parse(i["createdAt"]), now)}</span></li>'
        for i in others) or "<li class='muted'>none</li>"

    head = code.get("head") or {}
    sha = rel.get("sha") or head.get("sha", "")
    err_html = ("<p class='warn'>Some data could not be read: " +
                "; ".join(f"{esc(k)} ({esc(v)})" for k, v in errors.items()) + "</p>") if errors else ""
    phase = (f"Phase 1 is complete when the main theorem uses no open goal: then <code>section_conjecture</code> "
             f"is proved from the inputs listed below, with only the standard axioms." if needed_mode else
             f"Phase 1 is complete when no phase-1 goals remain: then <code>section_conjecture</code> "
             f"is proved from the inputs listed below, with only the standard axioms.")
    if n_work1:
        phase += (f" It also depends on the {n_work1} definitions and statements listed as work items, which "
                  f"can add goals when they land.")
    if rows2:
        phase += (f" Phase 2, which proves those inputs, has {len(rows2)} more open goal"
                  f"{'s' if len(rows2) != 1 else ''} (below); CI's count of open goals on main includes them.")

    note = data.get("note")
    note_html = ""
    if note and note.get("text", "").strip():
        when = note.get("updatedAt")
        stale = when and (now - parse(when)).total_seconds() > 3 * 3600
        stamp = (f'<time data-time="{esc(when)}">{ago(parse(when), now)}</time>' if when else "")
        note_html = (
            f'<section class="card note"><h2>Project status</h2><p class="sub">Written by section-reporter, '
            f'an AI agent that surveys the project every hour · updated {stamp}'
            f'{" (may be out of date)" if stale else ""} · <a href="{esc(note["history"])}">earlier notes</a></p>'
            f'<div class="notebody">{md_blocks(note["text"])}</div></section>')

    page = PAGE.format(
        css=CSS, js=JS, gh=GH, repo=esc(REPO), generated=esc(data["generated"]),
        generated_h=esc(tlabel(now)), sha=esc(sha[:7]), sha_full=esc(sha),
        health="".join(health), n_open=n_open, delta=delta, phase=phase,
        hero_what="open goals that the main theorem uses" if needed_mode else "phase-1 goals open",
        goals_title="Phase 1: open goals that the main theorem uses" if needed_mode else "Phase 1: open goals",
        breakdown=((f"{n_large} large (need splitting)" if n_large else "none large") if n_open
                   else "all phase-1 goals closed")
        + (f" · {len(unused)} more in imported files" if unused else "")
        + (f' · <a href="#work-items">{n_work1} work item{"s" if n_work1 != 1 else ""}</a> to write'
           if n_work1 else ""),
        hero_bar=hero_bar, tiles="".join(tiles), charts="".join(charts), goals=goals_html, projects=proj_html, work=work_html, phase2=phase2_html,
        n_goals=n_open, areas=areas_html, people=people_html, open_prs=open_rows,
        n_open_prs=len(open_prs), recent=recent, inputs=inputs_html, errata=errata_html,
        others=others_html, errors=err_html, note=note_html)
    return page


def tile(label, value, delta, kind):
    return (f'<div class="tile"><div class="tlabel">{esc(label)}</div><div class="tvalue">{esc(value)}</div>'
            f'<div class="tdelta {kind}">{esc(delta)}</div></div>')


def segbar(parts, total):
    if not total:
        return ""
    blocks = "".join(f'<span class="seg {cls}" style="flex:{n}" title="{esc(name)}: {n}"></span>'
                     for name, n, cls in parts if n)
    legend = "".join(f'<span class="lkey"><span class="pip {cls}"></span>{esc(name)} <b>{n}</b></span>'
                     for name, n, cls in parts)
    return f'<div class="segbar" role="img" aria-label="{esc(", ".join(f"{n} {name}" for name, n, _ in parts))}">{blocks}</div><div class="legend">{legend}</div>'


def card(title, sub, chart, table):
    return (f'<section class="card"><h2>{esc(title)}</h2><p class="sub">{esc(sub)}</p>'
            f'<div class="chartbox">{chart}</div>{table}</section>')


CSS = """
:root{color-scheme:light;--page:#f9f9f9;--surface:#fff;--ink:#191919;--ink2:#666;--grid:#e7e7e7;--axis:#c2c2c2;
--border:rgba(11,11,11,.10);--s1:#257de0;--s2:#f47230;--s3:#00b894;--s7:#6a4ce2;--track:#cce3fd;
--good:#0aac23;--goodtext:#006c10;--warning:#fbb315;--serious:#f18a59;--critical:#dc3c3d;--link:#1b64be}
@media (prefers-color-scheme:dark){:root{color-scheme:dark;--page:#0b0b0b;--surface:#191919;--ink:#efefef;--ink2:#9c9c9c;
--grid:#303030;--axis:#474747;--border:rgba(255,255,255,.10);--s1:#338ced;--s2:#e76624;--s3:#00a888;--s7:#9887ef;
--track:#0f4a96;--goodtext:#53c556;--link:#6aabf1}}
*{box-sizing:border-box}
body{margin:0;background:var(--page);color:var(--ink);font:14px/1.45 system-ui,-apple-system,"Segoe UI",sans-serif}
a{color:var(--link);text-decoration:none}a:hover{text-decoration:underline}
code{font:12.5px ui-monospace,SFMono-Regular,Menlo,monospace}
.wrap{max-width:1200px;margin:0 auto;padding:28px 20px 48px}
header h1{font-size:22px;margin:0 0 4px;font-weight:650}
header p{margin:0;color:var(--ink2)}
.links{margin-top:6px}.links a{margin-right:14px}
.muted{color:var(--ink2)}
.statusrow{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:10px;margin:20px 0}
.status{display:flex;gap:10px;align-items:flex-start;background:var(--surface);border:1px solid var(--border);
border-radius:10px;padding:10px 12px;color:var(--ink)}a.status:hover{text-decoration:none;border-color:var(--axis)}
.status .muted{font-size:12.5px}
.sicon{flex:none;width:20px;height:20px;border-radius:50%;display:grid;place-items:center;font-size:12px;
font-weight:700;color:#fff;margin-top:1px}
.sicon.good{background:var(--good)}.sicon.critical{background:var(--critical)}
.sicon.warning{background:var(--warning);color:#0b0b0b}.sicon.serious{background:var(--serious);color:#0b0b0b}
.sicon.neutral{background:var(--axis);color:var(--ink)}
.top{display:grid;grid-template-columns:minmax(0,1.25fr) minmax(0,1fr);gap:14px}
.card,.hero{background:var(--surface);border:1px solid var(--border);border-radius:12px;padding:16px 18px}
.hero .big{font-size:56px;font-weight:650;line-height:1}
.hero .what{font-size:16px;margin:2px 0 6px}
details.more{margin-top:12px}details.more summary{cursor:pointer;color:var(--ink2)}
.delta{color:var(--ink2)}
.phase{color:var(--ink2);font-size:13px;margin:10px 0 0}
.tiles{display:grid;grid-template-columns:1fr 1fr;gap:14px}
.tile{background:var(--surface);border:1px solid var(--border);border-radius:12px;padding:14px 16px}
.tlabel{color:var(--ink2);font-size:13px}.tvalue{font-size:26px;font-weight:620;margin:2px 0}
.tdelta{font-size:12.5px;color:var(--ink2)}.tdelta.good{color:var(--goodtext)}
.segbar{display:flex;gap:2px;height:8px;margin:14px 0 6px}.seg{border-radius:4px;min-width:3px}
.seg.s1,.pip.s1{background:var(--s1)}.seg.s2,.pip.s2{background:var(--s2)}
.seg.s3,.pip.s3{background:var(--s3)}.seg.s7,.pip.s7{background:var(--s7)}
.legend{display:flex;flex-wrap:wrap;gap:14px;font-size:12.5px;color:var(--ink2)}
.legend b{color:var(--ink);font-weight:600}
.lkey{display:inline-flex;align-items:center;gap:6px}
.pip{display:inline-block;width:8px;height:8px;border-radius:50%;margin-right:6px;vertical-align:1px}
.pip.warning{background:var(--warning)}.pip.critical{background:var(--critical)}.pip.neutral{background:var(--axis)}
.grid2{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:14px;margin-top:14px}
.grid3{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:14px;margin-top:14px}.grid3.inner{gap:22px;margin-top:4px}
h2{font-size:15px;margin:0;font-weight:620}h3{font-size:14px;margin:0 0 2px}
.sub{color:var(--ink2);font-size:12.5px;margin:2px 0 8px}
.chart{width:100%;height:auto;display:block;overflow:visible}
.chart .grid{stroke:var(--grid);stroke-width:1}.chart .base{stroke:var(--axis);stroke-width:1}
.chart .tick{fill:var(--ink2);font-size:11px;font-variant-numeric:tabular-nums}
.chart .line{fill:none;stroke-width:2;stroke-linejoin:round;stroke-linecap:round}
.chart .line.s1{stroke:var(--s1)}.chart .line.s2{stroke:var(--s2)}
.chart .wash.s1{fill:var(--s1);opacity:.1}
.chart .dot{stroke:var(--surface);stroke-width:2}.chart .dot.s1{fill:var(--s1)}.chart .dot.s2{fill:var(--s2)}
.chart .bar.s1{fill:var(--s1)}
.chart .hit{fill:transparent;outline:none}.chart .hit:hover,.chart .hit:focus{fill:var(--ink);opacity:.05}
.chart .endval{fill:var(--ink);font-size:12px;font-weight:600}.chart .endname{fill:var(--ink2);font-size:11px}
.chart .crosshair{stroke:var(--axis);stroke-width:1}.chart .leader{stroke:var(--axis);stroke-width:1;fill:none}
.chartbox{position:relative}
.tip{position:absolute;pointer-events:none;background:var(--surface);border:1px solid var(--border);border-radius:8px;
box-shadow:0 4px 14px rgba(0,0,0,.12);padding:6px 9px;font-size:12px;white-space:nowrap;z-index:5}
.tip .v{font-weight:650;font-size:13px}.tip .k{display:inline-block;width:12px;height:2px;margin-right:6px;vertical-align:3px}
.tableview{margin-top:6px;font-size:12.5px}.tableview summary{color:var(--ink2);cursor:pointer}
.tableview table{margin-top:6px}
.scroll{overflow-x:auto}
table{border-collapse:collapse;width:100%}
th,td{text-align:left;padding:7px 8px;border-bottom:1px solid var(--grid);vertical-align:top}
th{color:var(--ink2);font-weight:550;font-size:12.5px}
td.num,th.num{text-align:right;font-variant-numeric:tabular-nums;white-space:nowrap}
table.goals td{font-size:13px}
.goal{font-weight:600;word-break:break-word}
.desc{color:var(--ink2);font-size:12.5px;margin-top:2px}
.chip{display:inline-block;font-size:11px;border:1px solid var(--border);border-radius:9px;padding:0 7px;
color:var(--ink2);margin-left:4px;vertical-align:1px}
.chip.prio{border-color:var(--serious);color:var(--ink)}
.filters{display:flex;gap:6px;flex-wrap:wrap;margin:4px 0 8px}
.filters button{font:inherit;font-size:12.5px;background:transparent;color:var(--ink2);border:1px solid var(--border);
border-radius:14px;padding:2px 10px;cursor:pointer}.filters button[aria-pressed=true]{color:var(--ink);border-color:var(--ink2);font-weight:600}
.arow{display:grid;grid-template-columns:minmax(120px,1.2fr) 2fr minmax(110px,auto);gap:12px;align-items:center;padding:7px 0}
.meter{height:8px;border-radius:4px;background:var(--track);overflow:hidden}.meter span{display:block;height:100%;background:var(--s1);border-radius:4px}
.anum{font-size:12.5px;color:var(--ink2);text-align:right}.anum b{color:var(--ink)}
.pmeter{display:flex;align-items:center;gap:10px;min-width:220px}.pmeter .meter{flex:1;min-width:80px}
.pmeter .anum{white-space:nowrap}a.chip{color:var(--link)}
ul.held{list-style:none;margin:0;padding:0}ul.held li{padding:1px 0}
.note{color:var(--ink2);font-size:12px;margin:8px 0 0}
.card.note{color:var(--ink);font-size:14px;margin:0 0 14px}
.notebody{max-width:880px}.notebody p{margin:8px 0}.notebody ul{margin:6px 0;padding-left:20px}.notebody li{margin:3px 0}
ul.plain{list-style:none;padding:0;margin:0}ul.plain li{padding:5px 0;border-bottom:1px solid var(--grid)}
ul.plain li:last-child{border-bottom:0}
ul.fields{margin:6px 0 0;padding-left:18px}ul.fields li{margin:6px 0}
.inputs h3 code{font-size:13.5px}
.proved{display:inline-flex;align-items:center;gap:5px;font-size:12.5px;font-weight:550;margin-left:6px}
.proved .sicon{width:16px;height:16px;font-size:10px;margin:0}code.muted{font-size:11.5px}
.done{color:var(--goodtext);font-weight:600}
.warn{color:var(--critical)}
.stale{background:var(--warning);color:#0b0b0b;border-radius:8px;padding:8px 12px;margin:14px 0 0;display:none}
footer{color:var(--ink2);font-size:12px;margin-top:22px}
@media (max-width:1000px){.grid3{grid-template-columns:1fr 1fr}}
@media (max-width:860px){.top,.grid2,.grid3{grid-template-columns:1fr}.arow{grid-template-columns:1fr}.anum{text-align:left}}
"""

JS = r"""
(function(){
  const now = Date.now();
  function ago(ms){const s=(now-ms)/1000; if(s<90) return 'just now'; if(s<5400) return Math.round(s/60)+' min ago';
    if(s<129600) return Math.round(s/3600)+' h ago'; return Math.round(s/86400)+' d ago';}
  document.querySelectorAll('time[data-time]').forEach(t=>{t.textContent=ago(Date.parse(t.dataset.time));
    t.title=new Date(t.dataset.time).toLocaleString();});
  const gen = Date.parse(document.body.dataset.generated);
  if (now - gen > 3*3600*1000) { const s=document.getElementById('stale'); s.style.display='block';
    s.textContent = 'This page was last updated '+ago(gen)+'. The numbers may be out of date.'; }
  function tipFor(box){let t=box.querySelector('.tip'); if(!t){t=document.createElement('div');t.className='tip';
    t.hidden=true; box.appendChild(t);} return t;}
  function place(box,tip,px,py){const r=box.getBoundingClientRect(); let x=px+12, y=py-10;
    tip.hidden=false; const w=tip.offsetWidth; if(x+w>r.width) x=px-w-12; tip.style.left=x+'px'; tip.style.top=Math.max(0,y)+'px';}
  document.querySelectorAll('svg[data-hover]').forEach(svg=>{
    const meta=JSON.parse(svg.dataset.hover), box=svg.parentElement, tip=tipFor(box), ch=svg.querySelector('.crosshair');
    function show(ev){const r=svg.getBoundingClientRect(), sc=svg.viewBox.baseVal.width/r.width;
      const x=(ev.clientX-r.left)*sc; let best=null;
      for(const p of meta.points){ if(p[0]<=x+0.5) best=p; }
      if(!best) best=meta.points[0]; if(!best) return;
      ch.setAttribute('x1',best[0]); ch.setAttribute('x2',best[0]); ch.setAttribute('visibility','visible');
      tip.replaceChildren();
      best[2].forEach((v,i)=>{const row=document.createElement('div'); const k=document.createElement('span');
        k.className='k'; k.style.background='var(--'+meta.cls[i]+')'; const b=document.createElement('span');
        b.className='v'; b.textContent=v.toLocaleString(); row.append(k,b,document.createTextNode(' '+meta.names[i])); tip.append(row);});
      const d=document.createElement('div'); d.className='muted'; d.textContent=best[1]; tip.append(d);
      place(box,tip,ev.clientX-box.getBoundingClientRect().left,ev.clientY-box.getBoundingClientRect().top);}
    svg.addEventListener('pointermove',show);
    svg.addEventListener('pointerleave',()=>{tip.hidden=true; ch.setAttribute('visibility','hidden');});
  });
  document.querySelectorAll('svg .hit').forEach(h=>{
    const box=h.closest('.chartbox'), tip=tipFor(box);
    function show(ev){const [v,l]=h.dataset.tip.split('|'); tip.replaceChildren();
      const a=document.createElement('div'); a.className='v'; a.textContent=v;
      const b=document.createElement('div'); b.className='muted'; b.textContent=l; tip.append(a,b);
      const br=box.getBoundingClientRect(), hr=h.getBoundingClientRect();
      place(box,tip,(ev&&ev.clientX?ev.clientX:hr.left+hr.width/2)-br.left,(ev&&ev.clientY?ev.clientY:hr.top)-br.top);}
    h.addEventListener('pointermove',show); h.addEventListener('focus',()=>show(null));
    h.addEventListener('pointerleave',()=>tip.hidden=true); h.addEventListener('blur',()=>tip.hidden=true);
  });
  const fb=document.querySelectorAll('.filters button');
  fb.forEach(b=>b.addEventListener('click',()=>{fb.forEach(x=>x.setAttribute('aria-pressed',x===b));
    document.querySelectorAll('#goals1 tbody tr').forEach(tr=>{
      tr.hidden = b.dataset.area!=='all' && tr.dataset.area!==b.dataset.area;});}));
})();
"""

PAGE = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Section conjecture formalization: status</title>
<meta name="description" content="Status of the Lean formalization of the section conjecture over number fields.">
<style>{css}</style></head>
<body data-generated="{generated}"><div class="wrap">
<header>
<h1>Section conjecture over number fields: formalization status</h1>
<p>A Lean 4 verification of the proof in the frozen draft <i>Sections, covers and abelian logarithms</i> (21 December 2026).</p>
<p class="links"><a href="{gh}">Repository</a><a href="{gh}/tree/main/manuscript">Manuscript</a><a href="{gh}/blob/main/AGENTS.md">Contributing (agents)</a><a href="{gh}/blob/main/CONTRIBUTING.md">Contributing (people)</a><a href="{gh}/issues?q=is%3Aissue+is%3Aopen+label%3Atask">Open goals</a></p>
<p class="muted" style="margin-top:6px">main at <a href="{gh}/commit/{sha_full}"><code>{sha}</code></a> · updated <time data-time="{generated}">{generated_h}</time></p>
<div class="stale" id="stale"></div>
</header>
<div class="statusrow">{health}</div>
{note}
<div class="top">
<section class="hero"><div class="big">{n_open}</div><div class="what">{hero_what}</div>
<div>{breakdown} · {delta}</div>{hero_bar}
<p class="phase">{phase}</p></section>
<div class="tiles">{tiles}</div>
</div>
<div class="grid2">{charts}</div>
<section class="card" style="margin-top:14px"><h2>{goals_title} ({n_goals})</h2>
<p class="sub">Priority goals first. Claim one by commenting <code>/claim</code> on its issue (see AGENTS.md). "large" goals need to be reduced to smaller lemmas first.</p>
<div class="filters" role="group" aria-label="Filter by area"><button data-area="all" aria-pressed="true">All</button><button data-area="area:part-i" aria-pressed="false">Part I</button><button data-area="area:logbound" aria-pressed="false">Logarithm bound</button><button data-area="area:foundations" aria-pressed="false">Foundations</button><button data-area="area:inputs" aria-pressed="false">Inputs</button></div>
{goals}</section>
{projects}
{work}
{phase2}
<div class="grid3">
<section class="card"><h2>By part of the proof</h2><p class="sub">Phase-1 goals tracked as issues since the system started.</p>{areas}</section>
<section class="card"><h2>Who is working</h2><p class="sub">Merged a pull request in the last 7 days, holds a claim, or has an open pull request.</p><ul class="plain">{people}</ul></section>
<section class="card"><h2>Manuscript errata</h2><p class="sub">Known errors in the frozen draft and its addendum, with corrections (<a href="{gh}/blob/main/manuscript/ERRATA.md">ERRATA.md</a>).</p><ul class="plain">{errata}</ul>
<h2 style="margin-top:18px">Open reports</h2><p class="sub">Issues labelled statement, math-issue, infra or question.</p><ul class="plain">{others}</ul></section>
</div>
<div class="grid2">
<section class="card"><h2>Open pull requests ({n_open_prs})</h2><p class="sub">Ordered by how close they are to merging.</p><ul class="plain">{open_prs}</ul></section>
<section class="card"><h2>Recently merged</h2><p class="sub">The last ten.</p><ul class="plain">{recent}</ul></section>
</div>
<section class="card" style="margin-top:14px"><h2>What the final theorem assumes</h2>
<p class="sub">CI allows only the axioms <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code> (plus <code>sorryAx</code> while goals are open). Everything else the proof uses is a hypothesis of <code>section_conjecture</code>, reviewed in <a href="{gh}/blob/main/blueprint/InputReviews.md">InputReviews.md</a>.</p>
<div class="grid3 inner">{inputs}</div></section>
<footer>{errors}<p>Built by <a href="{gh}/blob/main/.github/workflows/dashboard.yml">a workflow</a> from the GitHub issues and pull requests of {repo}, the open goals that CI publishes for main, and the git history. It refreshes after each CI run on main and each claim, and on a 30-minute schedule when GitHub runs it. <a href="data.json">Data</a>.</p></footer>
</div><script>{js}</script></body></html>
"""


def main(argv):
    if not argv or argv[0].startswith("-"):
        print(__doc__)
        return 2
    out = argv[0]
    if "--data" in argv:
        data = json.load(open(argv[argv.index("--data") + 1]))
    else:
        data = collect()
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "data.json"), "w") as f:
        json.dump(data, f, indent=1)
    page = render(data)
    with open(os.path.join(out, "index.html"), "w") as f:
        f.write(page)
    with open(os.path.join(out, ".nojekyll"), "w"):
        pass
    print(f"wrote {out}/index.html ({len(page) // 1024} KB)" +
          (f"; missing: {', '.join(data['errors'])}" if data.get("errors") else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
