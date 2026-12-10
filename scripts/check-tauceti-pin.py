"""Check TauCeti's audited snapshot against its official annotated tag, before running Lake."""
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

upstream = "https://github.com/TauCetiProject/TauCeti"
requirements = tomllib.loads(Path("lakefile.toml").read_text())["require"]
packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
sources = [entry for entry in requirements if entry["name"] == "TauCeti"]
pins = [entry for entry in packages if entry["name"] == "TauCeti"]
if len(sources) != 1 or len(pins) != 1:
    sys.exit("Expected one TauCeti requirement and one manifest entry.")
source, pin = sources[0], pins[0]
tag = source.get("rev", "")
if not re.fullmatch(r"main-\d{4}-\d{2}-\d{2}", tag):
    sys.exit("Choose an audited TauCeti nightly tag (main-YYYY-MM-DD).")
if (source.get("git") != upstream or pin.get("url") != upstream
        or pin.get("type") != "git" or pin.get("inputRev") != tag):
    sys.exit("The TauCeti requirement and manifest must name the official repository and the same tag.")
ref = f"refs/tags/{tag}^{{}}"
output = subprocess.check_output(["git", "ls-remote", "--exit-code", upstream, ref], text=True)
if output.strip().split() != [pin.get("rev"), ref]:
    sys.exit(f"The locked TauCeti commit does not match the official annotated tag {tag}.")
print(f"Verified TauCeti {tag} at {pin['rev']}.")
