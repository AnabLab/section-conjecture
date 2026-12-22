#!/usr/bin/env bash
# Reject constructs that proofs never need: axioms, unsafe code, kernel
# bypasses, and code that runs when a file is compiled (it would run on every
# contributor's and reviewer's machine). Text search only, so CI runs it
# before it compiles anything.
#
#   scripts/check-sources.sh [FILE_OR_DIR...]
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
[ $# -gt 0 ] || set -- SectionConjecture SectionConjecture.lean
status=0

scan() { grep -rnE --include='*.lean' "$1" "${@:3}" && { echo "::error::$2"; status=1; }; return 0; }

scan 'skipKernelTC|addDeclWithoutChecking|implemented_by|native_decide|\bofReduceBool\b|(@\[|attribute *\[)[^]]*\bextern\b|^\s*((private|protected|noncomputable|@\[[^]]*\]) *)*(axiom|unsafe)\s|set_option\s+debug\.' \
  "forbidden construct (axiom, unsafe code, native_decide or kernel bypass)" "$@"
scan '#(eval|exit|guard|synth|reduce)|\brun_(cmd|elab|meta|tac)\b|\bby_elab\b|\beval%|\bIO\.|\b(builtin_)?(initialize|simproc|dsimproc)(_decl)?\b|(@\[|attribute *\[)[^]]*\b((builtin_)?init|command_elab|term_elab|tactic|macro|app_unexpander|delab)\b|^\s*((local|scoped|private|@\[[^]]*\]) *)*(elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat)\b' \
  "code that runs at compile time (#eval, run_cmd, IO, initialize, custom syntax, macros or elaborators)" "$@"
exit $status
