#!/usr/bin/env bash
# Reject constructs that proofs never need: axioms, unsafe code, kernel
# bypasses, and code that runs when a file is compiled (it would run on every
# contributor's and reviewer's machine). Text search only, so CI runs it
# before it compiles anything. See scripts/check_sources.py.
#
#   scripts/check-sources.sh [FILE_OR_DIR...]
exec python3 -I "$(dirname "$0")/check_sources.py" "$@"
