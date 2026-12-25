#!/usr/bin/env bash
# Build in the merge queue, sharing compiled modules with the other entries.
#
#   scripts/queue-build.sh [SECONDS]
#
# Takes what other entries have compiled, runs `lake build` (for at most SECONDS), and packs
# in /tmp/queue-modules what this run has compiled, for the others (scripts/queue-cache.py).
# Sets the step output `done=true` once everything is built. Stopping `lake build` is safe:
# Lake compiles the modules it hadn't finished again. A compile error still fails the step.
set -euo pipefail
share() { timeout 150 python3 "$(dirname "$0")/queue-cache.py" "$@" || echo ">> queue-cache.py $1 failed"; }
share get
rc=0 # What is compiled doesn't get to see the token.
env -u GH_TOKEN timeout -k 20 "${1:-0}" lake build || rc=$? # 0: no limit
case $rc in
  0) share record; echo "done=true" >> "${GITHUB_OUTPUT:-/dev/null}" ;;
  124 | 137) echo ">> not everything is built yet" ;;
  *) exit "$rc" ;;
esac
rm -rf /tmp/queue-modules
share put /tmp/queue-modules
