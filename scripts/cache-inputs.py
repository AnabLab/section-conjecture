"""List the Mathlib imports required by this project's Lean sources."""
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
tau = root / ".lake/packages/TauCeti"
pending = [root / "SectionConjecture.lean", *(root / "SectionConjecture").rglob("*.lean")]
visited = set()
mathlib = set()
while pending:
    path = pending.pop()
    if path in visited:
        continue
    visited.add(path)
    for name in re.findall(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", path.read_text()):
        if name.startswith("Mathlib."):
            mathlib.add(name)
        elif name.startswith("TauCeti."):
            pending.append(tau.joinpath(*name.split(".")).with_suffix(".lean"))
print("\n".join(sorted(mathlib)))
