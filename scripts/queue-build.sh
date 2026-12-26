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
# Entries that start together compile the same modules at the same time. So a build without a
# limit stops now and then to look whether another entry has finished some of them meanwhile. On
# 26 December the first entry compiled for 100 minutes, when a later one had everything after 60.
# The last round has no limit, so a module that takes long gets done in any case.
rounds=(900 1200 1800 0)
[ $# -eq 0 ] || rounds=("$1")
for seconds in "${rounds[@]}"; do
  share get
  rc=0 # What is compiled doesn't get to see the token.
  env -u GH_TOKEN timeout -k 20 "$seconds" lake build || rc=$? # 0: no limit
  case $rc in
    0) share record; echo "done=true" >> "${GITHUB_OUTPUT:-/dev/null}"; break ;;
    124 | 137) # Without a limit, something else stopped the build, such as a lack of memory.
      [ "$seconds" != 0 ] || exit "$rc"
      echo ">> not everything is built yet" ;;
    *) exit "$rc" ;;
  esac
done
rm -rf /tmp/queue-modules
share put /tmp/queue-modules
