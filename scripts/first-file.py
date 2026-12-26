#!/usr/bin/env python3
"""Fetch the Mathlib imports of one file and check it with the project's Lean options.

    scripts/cache-get.sh --file SectionConjecture/Example.lean

Uses the repository's pinned toolchain. Lake still fetches dependency sources.
This leaves full builds, locks and CI checks unchanged.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
# Same options as the project target in lakefile.lean.
OPTIONS = ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false")


def run(*args, capture=False):
    return subprocess.run(args, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None,
                          env=dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1")).stdout


def roots(file):
    # Lean can return success with errors inside the JSON. Ask its header parser
    # before fetching packages. It also handles nested comments and import modifiers.
    try:
        item, = json.loads(run("lean", "--deps-json", str(file), capture=True))["imports"]
        if item["errors"]:
            sys.exit("\n".join(item["errors"]))
        entries = item["result"]["imports"]
        if not isinstance(entries, list) or not all(isinstance(i["module"], str) for i in entries):
            raise ValueError
        imports = [i["module"] for i in entries]
    except (KeyError, TypeError, ValueError):
        sys.exit("Could not read imports with the pinned Lean toolchain.")
    wanted = []
    for name in dict.fromkeys(imports):
        if not re.fullmatch(r"(?:Mathlib|Lean|Std|Init)(?:\.[A-Za-z_][A-Za-z_0-9]*)*", name):
            sys.exit(f"Unsupported first-file import {name!r}. See AGENTS.md for full setup.")
        if name == "Mathlib" or name.endswith(".lean"):
            sys.exit(f"Use a specific Mathlib module name instead of {name!r}.")
        if name.startswith("Mathlib."):
            wanted.append(name)
    return wanted


def main(file):
    file = Path(file).resolve()
    if file.suffix != ".lean" or not file.is_file():
        sys.exit(f"Expected a Lean file, got {file}")
    original = file.read_bytes()
    run("scripts/check-sources.sh", str(file))
    wanted = roots(file)
    if wanted:
        run("scripts/fetch-stacks.sh")
        run("lake", "exe", "cache", "get", *wanted)
        run("scripts/patch-oai-deps.sh")
        run("scripts/patch-compat.sh", "TauCeti", "Stacks")
        # Missing imports must fail here. Do not start a dependency build.
        run("lake", "env", "lean", *OPTIONS, str(file))
    else:
        # An empty 'cache get' would download all of Mathlib.
        run("lean", *OPTIONS, str(file))
    if file.read_bytes() != original:
        sys.exit("The file changed during the check. Run it again.")
    print(f"Lean checked {file.name} only. CI still needs to check the project.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    try:
        main(sys.argv[1])
    except subprocess.CalledProcessError as e:
        sys.exit(e.returncode)
    except OSError as e:
        sys.exit(str(e))
