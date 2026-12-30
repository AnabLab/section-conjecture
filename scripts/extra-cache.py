#!/usr/bin/env python3
"""The extra dependency cache: build outputs that only some files need.

The dependency cache (scripts/cache-get.sh) holds what main imports, except
Stacks. The extra cache, release `deps-extra-<key>`, holds further modules
grouped by prefix and Stacks modules grouped by the targets that import them.

  scripts/extra-cache.py missing
      The dependency modules that the project's files import, directly or not,
      and that have no .olean here.
  scripts/extra-cache.py files | files0
      The dependency cache outputs, one per line or NUL-delimited for tar.
  scripts/extra-cache.py assets INDEX
      The release assets that contain them, according to INDEX.
  scripts/extra-cache.py pack ARCHIVE... BASE OUT
      Split the ARCHIVEs (from scripts/do-build.sh) into group archives and an
      index in the new directory OUT, without the files that are already in
      the archive BASE (the dependency cache). A file that is in several
      ARCHIVEs comes from the first of them.
  scripts/extra-cache.py repack LIBRARY BASE OUT
      In the extra cache OUT that `pack` made, replace the groups of one library,
      such as TauCeti, by what is compiled in this checkout. Stops if that
      would lose modules that OUT has now.
  scripts/extra-cache.py add ARCHIVE BASE OUT
      Add the modules of ARCHIVE that neither BASE nor the extra cache OUT has.
      They go into new archives; the ones that OUT has stay as they are.
  scripts/extra-cache.py stacks OUT MODULE...
      Add just the Stacks modules needed for these targets, built here, to
      the existing extra cache OUT. Shared imports go in their own archive.
      Include the previous targets to split existing groups for partial downloads.
      This leaves published groups intact. If a published source changes, its
      existing archives and any partial copies need a separate refresh.
"""
import concurrent.futures, json, os, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PACKAGES = os.path.join(ROOT, ".lake", "packages")
IMPORT = re.compile(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?((?:«[^»]*»|[^\s«»-])+)")
MATHLIB_DEPS = {"batteries", "aesop", "Qq", "proofwidgets", "plausible", "importGraph",
                "LeanSearchClient", "Cli"}
PART = 1900 * 1000 * 1000  # GitHub's limit for one asset is 2 GiB
# Lake writes such a file when it compiles a module and never reads it afterwards.
# They are most of the data, so no cache stores them.
SETUP = ".setup.json"


def imports(text):
    """The modules a Lean file imports. Stops at the first other command."""
    found, comment, pending = [], 0, ""
    for line in text.splitlines():
        bare = line.strip()
        if comment or bare.startswith("/-"):
            comment += line.count("/-") - line.count("-/")
            continue
        if not bare or bare.startswith("--") or bare in ("module", "prelude"):
            continue
        # Stacks wraps long module names onto the next line after "import".
        if bare in ("import", "public import", "meta import", "public meta import"):
            pending = bare + " "
            continue
        m = IMPORT.match(pending + line)
        pending = ""
        if not m:
            break
        found.append(m.group(1).replace("«", "").replace("»", ""))
    return found


def source_dirs():
    """(package directory, source directory) pairs of all dependencies but Mathlib."""
    with open(os.path.join(ROOT, "lake-manifest.json")) as f:
        manifest = json.load(f)
    pairs = []
    for p in manifest["packages"]:
        name = p["name"].strip("«»")
        if name == "mathlib":
            continue
        base = os.path.join(PACKAGES, name, p.get("subDir") or "")
        dirs = ["."]
        for config in ("lakefile.lean", "lakefile.toml"):
            path = os.path.join(base, config)
            if os.path.exists(path):
                dirs += re.findall(r'srcDir\s*:?=\s*"([^"]+)"', open(path, errors="replace").read())
        pairs += [(base, os.path.normpath(os.path.join(base, d))) for d in dict.fromkeys(dirs)]
    return pairs


def project():
    """{module: its imports} for the project's files."""
    out = {"SectionConjecture": imports(open(os.path.join(ROOT, "SectionConjecture.lean")).read())}
    for folder, _, names in os.walk(os.path.join(ROOT, "SectionConjecture")):
        for name in names:
            if name.endswith(".lean"):
                path = os.path.join(folder, name)
                module = os.path.relpath(path, ROOT)[:-5].replace(os.sep, ".")
                out[module] = imports(open(path, errors="replace").read())
    return out


def closure(roots=None):
    """The dependency modules that the project imports, directly or not, and
    whether each has an .olean here."""
    pairs, tops = source_dirs(), {}
    for base, src in pairs:
        if os.path.isdir(src):
            for entry in os.listdir(src):
                tops.setdefault(entry.removesuffix(".lean"), []).append((base, src))
    stack = list(roots) if roots is not None else [i for found in project().values() for i in found]
    seen, out = set(), {}
    while stack:
        module = stack.pop()
        if module in seen:
            continue
        seen.add(module)
        path = module.replace(".", "/")
        for base, src in tops.get(module.split(".")[0], []):
            file = os.path.join(src, path + ".lean")
            if os.path.exists(file):
                out[module] = os.path.exists(
                    os.path.join(base, ".lake/build/lib/lean", path + ".olean"))
                with open(file, errors="replace") as f:
                    stack += imports(f.read())
                break
    return out


def missing():
    return sorted(m for m, built in closure().items() if not built)


def group(module, prefixes):
    """The longest prefix that contains the module, or `rest`."""
    fits = [p for p in prefixes if module == p or module.startswith(p + ".")]
    return max(fits, key=len, default="rest")


def module_of(path):
    """The module a build output belongs to ('' if none)."""
    m = re.search(r"/\.lake/build/(?:lib/lean|ir)/(.+)$", path)
    if not m:
        return ""
    folder, _, name = m.group(1).rpartition("/")
    return (folder + "/" + name.split(".")[0]).strip("/").replace("/", ".")


def files(include_stacks=True):
    """The build outputs of the modules that the project imports, of Mathlib's
    own dependencies, and those of no particular module."""
    wanted, out = closure(), []
    for folder, _, names in os.walk(PACKAGES):
        path = os.path.relpath(folder, ROOT) + "/"
        if not include_stacks and path.startswith(".lake/packages/Stacks/"):
            continue
        if "/.lake/build/" in path and not path.startswith(".lake/packages/mathlib/"):
            everything = path.split("/")[2] in MATHLIB_DEPS
            out += [path + n for n in names if not n.endswith(SETUP)
                    and (everything or not module_of(path + n) or module_of(path + n) in wanted)]
    return sorted(out)


def is_stacks(module):
    return module.split(".", 1)[0] in ("Stacks", "StacksCore", "StacksFrontier")


def assets(index):
    groups = index["groups"]
    prefixes = [g for g in groups if g != "rest"]
    absent = set(missing())
    needed = {group(m, prefixes) for m in absent if not is_stacks(m)}
    for g, modules in index.get("stacks", {}).items():
        if absent.isdisjoint(modules):
            continue
        parts = index.get("stacksParts", {}).get(g)
        # If the index lacks a part, the original group still covers it.
        if parts and not absent.issuperset(modules) and all(groups.get(p) for p in parts):
            needed.update(p for p, ms in parts.items() if not absent.isdisjoint(ms))
        else:
            needed.add(g)
    return [a for g in sorted(needed & set(groups)) for a in groups[g]]


def make_groups(modules, prefix="", limit=300, small=30):
    """Prefixes that split the modules into groups of about `limit` or fewer."""
    if len(modules) <= limit:
        return {prefix or "rest"}
    depth = prefix.count(".") + 1 if prefix else 0
    children = {}
    for m in modules:
        parts = m.split(".")
        if len(parts) > depth + 1:
            children.setdefault(".".join(parts[:depth + 1]), []).append(m)
    # What is in no child, or in a small one, stays in this group.
    out = {prefix or "rest"}
    for child, inside in children.items():
        if len(inside) >= small:
            out |= make_groups(inside, child, limit, small)
    return out


def listing(archive):
    out = subprocess.run(["tar", "--zstd", "-tf", archive], check=True,
                         capture_output=True, text=True).stdout.splitlines()
    return [f for f in out if not f.endswith(("/", SETUP))]


def write_groups(tree, members, out, index, first):
    """Pack the files `members[g]` of the directory `tree` for each group g into new
    archives in OUT, numbered from `first`, and add them to the index."""
    def one(item):
        number, (g, names) = item
        stem = f"extra-{number:03d}-" + re.sub(r"[^A-Za-z0-9._-]", "_", g) + ".tar.zst.part"
        tar = subprocess.Popen(["tar", "-cf", "-", "-C", tree, "--null", "-T", "-"],
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        pipe = subprocess.Popen(
            ["bash", "-c", f'set -o pipefail; zstd -q -12 | split -b {PART} -d -a 2 - "$1"',
             "_", os.path.join(out, stem)], stdin=tar.stdout)
        tar.stdout.close()
        tar.stdin.write("\0".join(names).encode())
        tar.stdin.close()
        if tar.wait() or pipe.wait():
            raise RuntimeError(f"packing {g} failed")
        index["groups"][g] = index["groups"].get(g, []) \
            + sorted(f for f in os.listdir(out) if f.startswith(stem))
        index["modules"][g] = index["modules"].get(g, 0) + sum(f.endswith(".olean") for f in names)

    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        list(pool.map(one, enumerate(sorted(members.items()), first)))
    with open(os.path.join(out, "extra-index.json"), "w") as f:
        json.dump(index, f, indent=1, sort_keys=True)
    size = sum(os.path.getsize(os.path.join(out, a)) for g in index["groups"].values() for a in g)
    print(f"{len(index['groups'])} groups, {sum(index['modules'].values())} modules, {size >> 20} MiB")


def next_number(index):
    return 1 + max((int(a.split("-")[1]) for g in index["groups"].values() for a in g), default=-1)


def stacks(out, targets):
    """Group by the exact set of targets using each module. Grouping by prefix
    would make a target with 18 imports fetch hundreds of unrelated modules."""
    with open(os.path.join(out, "extra-index.json")) as f:
        index = json.load(f)
    known = {m for modules in index.setdefault("stacks", {}).values() for m in modules}
    first, users = next_number(index), {}
    for i, target in enumerate(targets):
        deps = closure([target])
        if not is_stacks(target) or target not in deps:
            sys.exit(f"unknown Stacks module: {target}")
        for m, built in deps.items():
            if is_stacks(m):
                if not built and m in known:
                    continue  # the old archive remains available
                if not built:
                    sys.exit(f"not compiled: {m}")
                users.setdefault(m, []).append(i)

    groups, members = {}, {}
    # A later target can need only part of an existing group. Keep its archive
    # and index entry for old clients and add smaller archives alongside it.
    for g, modules in index["stacks"].items():
        if g in index.get("stacksParts", {}) or not all(m in users for m in modules):
            continue
        if len({tuple(users[m]) for m in modules}) > 1:
            parts = index.setdefault("stacksParts", {})[g] = {}
            for m in modules:
                groups[m] = g + "-part-" + "-".join(map(str, users[m]))
                parts.setdefault(groups[m], []).append(m)
    for m, ids in sorted(users.items()):
        if m in known:
            continue
        g = f"Stacks-{first}-" + "-".join(map(str, ids))
        groups[m] = g
        index["stacks"].setdefault(g, []).append(m)
    build = os.path.join(PACKAGES, "Stacks", ".lake", "build")
    for m in groups:
        path = m.replace(".", "/")
        if not all(os.path.isfile(os.path.join(build, folder, path + suffix))
                   for folder, suffix in [("lib/lean", ".trace"), ("lib/lean", ".ilean"), ("ir", ".c")]):
            sys.exit(f"incomplete build outputs: {m}")
    for folder, _, names in os.walk(build):
        for name in names:
            path = os.path.relpath(os.path.join(folder, name), ROOT)
            g = groups.get(module_of(path))
            if g and not name.endswith(SETUP):
                members.setdefault(g, []).append(path)
    for names in members.values():
        names.sort()
    write_groups(ROOT, members, out, index, first)


def pack_tree(tree, files, out, library=""):
    """Pack these files of the directory `tree` into group archives and an index in OUT.
    With `library`, replace only the groups of that library in OUT."""
    modules = {f: module_of(f) for f in files}
    prefixes = make_groups(
        sorted({m for f, m in modules.items() if m and f.endswith(".olean")}), library)
    members = {}
    for f in files:
        members.setdefault(group(modules[f], prefixes - {"rest"}), []).append(f)
    index, first = {"groups": {}, "modules": {}}, 0
    if library:
        index = json.load(open(os.path.join(out, "extra-index.json")))
        first = next_number(index)
        for g in [g for g in index["groups"] if (g + ".").startswith(library + ".")]:
            for a in index["groups"].pop(g):
                os.remove(os.path.join(out, a))
            del index["modules"][g]
    write_groups(tree, members, out, index, first)


def pack(archives, base, out):
    known, files, sources = set(listing(base)), [], []
    for archive in archives:
        new = [f for f in listing(archive) if f not in known]
        known.update(new)
        files += new
        sources.append((archive, new))
    os.makedirs(out)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        for archive, names in sources:
            subprocess.run(["tar", "--zstd", "-xf", archive, "-C", tmp, "--null", "-T", "-"],
                           input="\0".join(names).encode(), check=True)
        pack_tree(tmp, files, out)


def repack(library, base, out):
    known, files = set(listing(base)), []
    for folder, _, names in os.walk(PACKAGES):
        path = os.path.relpath(folder, ROOT) + "/"
        if "/.lake/build/" in path and not path.startswith(".lake/packages/mathlib/"):
            files += [path + n for n in names if not n.endswith(SETUP)
                      and (module_of(path + n) + ".").startswith(library + ".")]
    complete = {module_of(f) for f in files if f.endswith(".olean")} \
        & {module_of(f) for f in files if f.endswith(".trace")}
    files = sorted(f for f in files if module_of(f) in complete and f not in known)
    index = json.load(open(os.path.join(out, "extra-index.json")))
    old = [os.path.join(out, a) for g, archives in index["groups"].items()
           if (g + ".").startswith(library + ".") for a in archives if a.endswith("part00")]
    lost = sorted({f for a in old for f in listing(a) if f.endswith(".olean")} - set(files) - known)
    if lost:
        sys.exit(f"{len(lost)} modules of {library} in {out} aren't compiled here, such as "
                 f"{module_of(lost[0])}; unpack the old archives here first")
    pack_tree(ROOT, files, out, library)


def added_groups(new, old, prefixes):
    """The group of each module in `new`, next to groups `prefixes` that hold the modules
    `old`. A module's group is its longest prefix, so a further prefix must not take
    modules in `old` away from the group that has them."""
    taken = {}
    for m in old:
        g, parts = group(m, prefixes), m.split(".")
        start = 0 if g == "rest" else g.count(".") + 1
        taken.update({".".join(parts[:n]): g for n in range(start + 1, len(parts) + 1)})
    further = {p for p in make_groups(sorted(new)) - {"rest"} if p not in taken}
    return {m: group(m, set(prefixes) | further) for m in new}


def add(archive, base, out):
    index = json.load(open(os.path.join(out, "extra-index.json")))
    archives = [os.path.join(out, a) for g in index["groups"].values() for a in g if a.endswith("part00")]
    if any(not a.endswith("part00") for g in index["groups"].values() for a in g):
        sys.exit("an archive of the extra cache has several parts, which `add` can't list")
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        extra = {f for files in pool.map(listing, archives) for f in files}
    known = {module_of(f) for f in extra | set(listing(base)) if f.endswith(".olean")}
    files = [f for f in listing(archive) if module_of(f) and module_of(f) not in known]
    new = {module_of(f) for f in files if f.endswith(".olean")}
    groups = added_groups(new, {module_of(f) for f in extra if f.endswith(".olean")},
                          set(index["groups"]) - {"rest"})
    members = {}
    for f in files:
        if module_of(f) in new:
            members.setdefault(groups[module_of(f)], []).append(f)
    print(f"{len(new)} new modules in {len(members)} archives")
    with tempfile.TemporaryDirectory(dir=os.path.dirname(os.path.abspath(out))) as tmp:
        subprocess.run(["tar", "--zstd", "-xf", archive, "-C", tmp, "--null", "-T", "-"],
                       input="\0".join(f for g in members.values() for f in g).encode(), check=True)
        write_groups(tmp, members, out, index, next_number(index))


if __name__ == "__main__":
    command, args = (sys.argv[1:2] or [""])[0], sys.argv[2:]
    if command == "missing" and not args:
        print("\n".join(missing()))
    elif command == "files" and not args:
        print("\n".join(files(include_stacks=False)))
    elif command == "files0" and not args:
        for name in files(include_stacks=False):
            sys.stdout.buffer.write(os.fsencode(name) + b"\0")
    elif command == "assets" and len(args) == 1:
        print("\n".join(assets(json.load(open(args[0])))))
    elif command == "pack" and len(args) >= 3:
        pack(args[:-2], *args[-2:])
    elif command == "repack" and len(args) == 3:
        repack(*args)
    elif command == "add" and len(args) == 3:
        add(*args)
    elif command == "stacks" and len(args) >= 2:
        stacks(args[0], args[1:])
    else:
        sys.exit(__doc__)
