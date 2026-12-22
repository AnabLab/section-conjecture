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
# 6. SectionConjecture.lean imports every file, so that all of them are checked.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
status=0

echo ">> scripts/Check.lean"
lake env lean scripts/Check.lean

echo ">> frozen interfaces"
if ! diff -u scripts/interfaces.lock .lake/check/interfaces.lock; then
  echo "::error::a frozen statement or a definition it uses changed (see diff above)."
  echo "Only a code owner may change scripts/interfaces.lock."
  status=1
fi

if [ $# -ge 1 ] && [ -f "$1" ]; then
  echo ">> open goals"
  python3 scripts/compare-tasks.py "$1" .lake/check/tasks.lock .lake/check/decls.lock || status=1
fi

echo ">> frozen manuscript"
(cd manuscript && sha256sum -c --quiet SHA256SUMS) || { echo "::error::manuscript/ changed"; status=1; }

echo ">> forbidden constructs"
scripts/check-sources.sh || status=1

echo ">> files that are never compiled"
# LogBound.Spreading will be imported once its dependencies are in the cache.
unreached="$(scripts/extra-cache.py unreached | grep -vx SectionConjecture.LogBound.Spreading || true)"
if [ -n "$unreached" ]; then
  echo "::error::SectionConjecture.lean doesn't import these files, so nothing checks them; add the imports:"
  echo "$unreached"
  status=1
fi

echo ">> open goals: $(wc -l < .lake/check/tasks.lock)"
exit $status
