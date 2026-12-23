#!/usr/bin/env python3
"""The extra dependency cache: build outputs that only some files need.

The dependency cache (scripts/cache-get.sh) holds what main imports. The extra
cache, release `deps-extra-<key>`, holds further modules, in one archive per
group (a prefix of module names), so that nobody downloads what they don't use.

  scripts/extra-cache.py missing [--main]
      The dependency modules that the project's files import, directly or not,
      and that have no .olean here. With --main, count only the files that
      SectionConjecture.lean imports, which is what `lake build` builds.
  scripts/extra-cache.py unreached
      The project's files that SectionConjecture.lean doesn't import, directly
      or not. CI rejects them, because it would never compile or check them.
  scripts/extra-cache.py files
      The build outputs that belong in the dependency cache (scripts/cache-put.sh).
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
"""
import concurrent.futures, json, os, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PACKAGES = os.path.join(ROOT, ".lake", "packages")
IMPORT = re.compile(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?((?:«[^»]*»|[^\s«»-])+)")
MATHLIB_DEPS = {"batteries", "aesop", "Qq", "proofwidgets", "plausible", "importGraph",
                "LeanSearchClient", "Cli"}
PART = 1900 * 1000 * 1000  # GitHub's limit for one asset is 2 GiB


def imports(text):
    """The modules a Lean file imports. Stops at the first other command."""
    found, comment = [], 0
    for line in text.splitlines():
        bare = line.strip()
        if comment or bare.startswith("/-"):
            comment += line.count("/-") - line.count("-/")
            continue
        if not bare or bare.startswith("--") or bare in ("module", "prelude"):
            continue
        m = IMPORT.match(line)
        if not m:
            break
        found.append(m.group(1).replace("«", "").replace("»", ""))
    return found


def source_dirs():
    """(package directory, source directory) pairs of all dependencies but Mathlib."""
    manifest = json.load(open(os.path.join(ROOT, "lake-manifest.json")))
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


def reached(modules):
    """The project's modules that SectionConjecture.lean imports, directly or not."""
    seen, stack = set(), ["SectionConjecture"]
    while stack:
        m = stack.pop()
        if m in modules and m not in seen:
            seen.add(m)
            stack += modules[m]
    return seen


def closure(main):
    """The dependency modules that the project imports, directly or not, and
    whether each has an .olean here. If `main`, only for what `lake build` builds."""
    pairs, tops = source_dirs(), {}
    for base, src in pairs:
        if os.path.isdir(src):
            for entry in os.listdir(src):
                tops.setdefault(entry.removesuffix(".lean"), []).append((base, src))
    modules = project()
    stack = [i for m in (reached(modules) if main else modules) for i in modules[m]]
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
                stack += imports(open(file, errors="replace").read())
                break
    return out


def missing(main=False):
    return sorted(m for m, built in closure(main).items() if not built)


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


def files():
    """The build outputs of the modules that the project imports, of Mathlib's
    own dependencies, and those of no particular module."""
    wanted, out = closure(main=True), []
    for folder, _, names in os.walk(PACKAGES):
        path = os.path.relpath(folder, ROOT) + "/"
        if "/.lake/build/" in path and not path.startswith(".lake/packages/mathlib/"):
            everything = path.split("/")[2] in MATHLIB_DEPS
            out += [path + n for n in names
                    if everything or not module_of(path + n) or module_of(path + n) in wanted]
    return sorted(out)


def assets(index):
    groups = index["groups"]
    prefixes = [g for g in groups if g != "rest"]
    needed = {group(m, prefixes) for m in missing()}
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
    out = subprocess.run(["tar", "-I", "zstd", "-tf", archive], check=True,
                         capture_output=True, text=True).stdout.splitlines()
    return [f for f in out if not f.endswith("/")]


def pack_tree(tree, files, out, library=""):
    """Pack these files of the directory `tree` into group archives and an index in OUT.
    With `library`, replace only the groups of that library in OUT."""
    modules = {f: module_of(f) for f in files}
    prefixes = make_groups(
        sorted({m for f, m in modules.items() if m and f.endswith(".olean")}), library)
    members = {}
    for f in files:
        members.setdefault(group(modules[f], prefixes - {"rest"}), []).append(f)
    index, first, path = {"groups": {}, "modules": {}}, 0, os.path.join(out, "extra-index.json")
    if library:
        index = json.load(open(path))
        first = 1 + max(int(a.split("-")[1]) for g in index["groups"].values() for a in g)
        for g in [g for g in index["groups"] if (g + ".").startswith(library + ".")]:
            for a in index["groups"].pop(g):
                os.remove(os.path.join(out, a))
            del index["modules"][g]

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
        index["groups"][g] = sorted(f for f in os.listdir(out) if f.startswith(stem))
        index["modules"][g] = sum(f.endswith(".olean") for f in names)

    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        list(pool.map(one, enumerate(sorted(members.items()), first)))
    json.dump(index, open(path, "w"), indent=1, sort_keys=True)
    size = sum(os.path.getsize(os.path.join(out, a)) for g in index["groups"].values() for a in g)
    print(f"{len(index['groups'])} groups, {sum(index['modules'].values())} modules, {size >> 20} MiB")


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
            subprocess.run(["tar", "-I", "zstd", "-xf", archive, "-C", tmp, "--null", "-T", "-"],
                           input="\0".join(names).encode(), check=True)
        pack_tree(tmp, files, out)


def repack(library, base, out):
    known, files = set(listing(base)), []
    for folder, _, names in os.walk(PACKAGES):
        path = os.path.relpath(folder, ROOT) + "/"
        if "/.lake/build/" in path and not path.startswith(".lake/packages/mathlib/"):
            files += [path + n for n in names
                      if (module_of(path + n) + ".").startswith(library + ".")]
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


if __name__ == "__main__":
    command, args = (sys.argv[1:2] or [""])[0], sys.argv[2:]
    if command == "missing" and args in ([], ["--main"]):
        print("\n".join(missing(main=bool(args))))
    elif command == "unreached" and not args:
        modules = project()
        print("\n".join(sorted(set(modules) - reached(modules))))
    elif command == "files" and not args:
        print("\n".join(files()))
    elif command == "assets" and len(args) == 1:
        print("\n".join(assets(json.load(open(args[0])))))
    elif command == "pack" and len(args) >= 3:
        pack(args[:-2], *args[-2:])
    elif command == "repack" and len(args) == 3:
        repack(*args)
    else:
        sys.exit(__doc__)
