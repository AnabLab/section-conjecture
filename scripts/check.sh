#!/usr/bin/env bash
# Run the repository checks that CI runs, after `lake build`:
#
#   scripts/check.sh [MAIN_TASKS_LOCK]
#
# 1. scripts/Check.lean: only the standard axioms (plus sorryAx), lists open
#    goals, writes the interface lock.
# 2. The frozen interfaces match scripts/interfaces.lock.
# 3. If MAIN_TASKS_LOCK is given: no open goal of main changed its statement.
# 4. The frozen manuscript is unchanged.
# 5. No kernel-bypassing options, unchecked declarations or compile-time code
#    execution in the sources.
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
  python3 scripts/compare-tasks.py "$1" .lake/check/tasks.lock || status=1
fi

echo ">> frozen manuscript"
(cd manuscript && sha256sum -c --quiet SHA256SUMS) || { echo "::error::manuscript/ changed"; status=1; }

echo ">> forbidden constructs"
if grep -rnE 'skipKernelTC|addDeclWithoutChecking|implemented_by|@\[extern|^\s*(private |protected )?axiom\s|^\s*unsafe\s' \
    --include='*.lean' SectionConjecture SectionConjecture.lean; then
  echo "::error::forbidden construct found (axioms, unsafe code or kernel bypass)"
  status=1
fi
# Code that runs when a file is compiled would run on every contributor's and
# reviewer's machine. Proofs never need it.
if grep -rnE '^\s*#(eval|exit)|\brun_(cmd|elab|meta|tac)\b|IO\.(Process|FS)|^\s*(builtin_)?initialize\b|@\[(builtin_)?init\b|^\s*(local |scoped )?(elab|elab_rules|macro|macro_rules|syntax)\b' \
    --include='*.lean' SectionConjecture SectionConjecture.lean; then
  echo "::error::compile-time code execution (#eval, run_cmd, IO, initialize, custom syntax or elaborators) is not allowed"
  status=1
fi

echo ">> open goals: $(wc -l < .lake/check/tasks.lock)"
exit $status
