#!/usr/bin/env bash
# Run the repository checks that CI runs, after `lake build`:
#
#   scripts/check.sh [MAIN_TASKS_LOCK]
#
# 1. scripts/Check.lean: only the standard axioms (plus sorryAx), lists open
#    goals, writes the interface lock.
# 2. The frozen interfaces match scripts/interfaces.lock.
# 3. If MAIN_TASKS_LOCK is given: no open goal of main, and no definition such a
#    goal uses, changed.
# 4. The frozen manuscript is unchanged.
# 5. scripts/check-sources.sh: no kernel bypasses and no compile-time code.
#
# With CHECK_MODULES="A B ...", 1 and 3 look only at these modules and what they import, and 2 is
# left out: CI does this for pull requests (scripts/light-build.py). The merge queue checks all.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
status=0

echo ">> scripts/Check.lean"
# With every file of the project imported, so that all of them are checked.
mkdir -p .lake/check
{ if [ -n "${CHECK_MODULES:-}" ]; then printf 'import %s\n' $CHECK_MODULES
  else find SectionConjecture -name '*.lean' | LC_ALL=C sort | sed 's#\.lean$##; s#/#.#g; s#^#import #'; fi
  if [ -n "${CHECK_MODULES:-}" ]; then sed '/^import SectionConjecture$/d' scripts/Check.lean
  else cat scripts/Check.lean; fi; } > .lake/check/Check.lean
lake env lean .lake/check/Check.lean

echo ">> frozen interfaces"
if [ -n "${CHECK_MODULES:-}" ]; then echo "left to the merge queue"
elif ! diff -u scripts/interfaces.lock .lake/check/interfaces.lock; then
  echo "::error::a frozen statement or a definition it uses changed (see diff above)."
  echo "Only a code owner may change scripts/interfaces.lock."
  status=1
fi

if [ $# -ge 1 ] && [ -f "$1" ]; then
  echo ">> open goals"
  python3 scripts/compare-tasks.py "$1" .lake/check/tasks.lock .lake/check/decls.lock || status=1
fi

echo ">> section variables of open goals (warnings only)"
python3 scripts/omitted-vars.py .lake/check/sorries.json ${1:+"$1"} || true

echo ">> frozen manuscript"
(cd manuscript && sha256sum -c --quiet SHA256SUMS) || { echo "::error::manuscript/ changed"; status=1; }

echo ">> forbidden constructs"
scripts/check-sources.sh || status=1

echo ">> open goals: $(wc -l < .lake/check/tasks.lock)"
exit $status
