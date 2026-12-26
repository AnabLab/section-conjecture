#!/usr/bin/env bash
# Exercise the checker and lock readers on an imported module. Needs just Lean.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cp "$root/lean-toolchain" .
mkdir scripts
touch scripts/interfaces.txt
export LEAN_PATH="$PWD"
unset CHECK_MODULES
cat > SectionConjecture.lean <<'LEAN'
import Lean
namespace SectionConjecture

def countdown (a b : Nat) : Nat :=
  if a = 0 then b else countdown (a - 1) (b + 1)
termination_by a
decreasing_by sorry

theorem helper : True := by as_aux_lemma => sorry
theorem caller : True := helper
theorem viaAux : True := by as_aux_lemma => exact helper
def reusesCountdown : Nat := countdown 3 4
def finished (a b : Nat) : Nat :=
  if h : a = 0 then b else finished (a - 1) (b + 1)
termination_by a
decreasing_by omega
private theorem hidden : True := by sorry
theorem viaPrivate : True := hidden
def typed : (fun _ : Nat => Type) (sorry : Nat) := Nat
opaque data : Nat := sorry
theorem ordinary : True := by sorry
theorem section_conjecture : True := by
  have := countdown 1 2
  exact caller
theorem section_conjecture_of_logBound : True := viaPrivate

end SectionConjecture
LEAN
lean -o SectionConjecture.olean SectionConjecture.lean
lean "$root/scripts/Check.lean"
python3 - "$root/scripts" <<'PY'
import json, runpy, sys
from pathlib import Path

p = Path(".lake/check")
compare = runpy.run_path(sys.argv[1] + "/compare-tasks.py")
classify = runpy.run_path(sys.argv[1] + "/classify-pr.py")
tasks = compare["read"](p / "tasks.lock")
decls = classify["read_decls"](p / "decls.lock")
goals = classify["read_goals"](p / "tasks.lock")
rows = json.loads((p / "sorries.json").read_text())
assert goals == tasks.keys() == {row["name"] for row in rows} <= decls.keys()
expected = {"countdown", "helper", "hidden", "typed", "data", "ordinary"}
assert len(rows) == len(expected) and {n.split(".")[-1] for n in goals} == expected, rows
needed = set((p / "needed.txt").read_text().split())
assert needed == {row["name"] for row in rows if row["needed"]}
assert {n.split(".")[-1] for n in needed} == {"countdown", "helper", "hidden"}, needed
errors = compare["errors"]({}, tasks)
assert len(errors) == 3 and any("new definition with sorry: SectionConjecture.countdown." in e
                                for e in errors), errors
why = classify["reasons"](["SectionConjecture.lean"], set(), {}, decls, set(), goals, [])
assert "adds the open goal SectionConjecture.countdown" in why, why
PY

# No lock entry can safely represent these. Check the partial build too.
cat >> SectionConjecture.lean <<'LEAN'
structure Holder where
  field : Nat := sorry
def _hiddenData : Nat := sorry
theorem mentions : _hiddenData = _hiddenData := rfl
def _nested (a b : Nat) : Nat := if a = 0 then b else _nested (a - 1) (b + 1)
termination_by a
decreasing_by sorry
theorem usesNested : _nested 1 2 = _nested 1 2 := rfl
theorem later.eq_2 : True := sorry
def later : Nat := 0
def «two words» : Nat := sorry
partial def loop (n : Nat) : Nat := if n = 0 then sorry else loop (n - 1)
axiom forbidden : True
LEAN
lean -o SectionConjecture.olean SectionConjecture.lean
if CHECK_MODULES=SectionConjecture lean "$root/scripts/Check.lean" > result 2>&1; then
  echo "Accepted an untracked sorry"
  exit 1
fi
grep -F 'untracked sorry in auxiliary declaration Holder.field._default' result
grep -F 'untracked sorry in auxiliary declaration _hiddenData' result
grep -Fx 'untracked sorry in auxiliary declaration _nested' result
grep -F 'untracked sorry in auxiliary declaration later.eq_2' result
grep -F 'open goal name contains whitespace: «two words»' result
grep -F 'untracked sorry in auxiliary declaration loop._unsafe_rec' result
grep -F 'forbidden depends on axiom forbidden' result
