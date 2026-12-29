#!/usr/bin/env bash
# Only installed inside a timed queue round's temporary Lean toolchain.
# Let a compiler that already started finish. Refuse new modules at the deadline.
set -eu
if [[ " $* " != *" -o "* ]]; then exec "$QUEUE_LEAN" "$@"; fi
if (( EPOCHSECONDS >= QUEUE_STOP )); then
  : > "$LEAN_SYSROOT/deferred"
  exit 75
fi
# A failed compilation must fail the round even if a different target was deferred.
"$QUEUE_LEAN" "$@" || { rc=$?; : > "$LEAN_SYSROOT/failed"; exit "$rc"; }
