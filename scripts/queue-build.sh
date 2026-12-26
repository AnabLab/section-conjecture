#!/usr/bin/env bash
# One round of a build in the merge queue, sharing compiled modules with the other entries.
#
#   scripts/queue-build.sh
#
# Takes what other entries have compiled, runs `lake build` for the time of this round, and packs
# in /tmp/queue-modules what this run has compiled, for the others (scripts/queue-cache.py).
# The workflow calls it again and again. PART counts the rounds, and BUILT=true says that
# everything is built. Stopping `lake build` is safe: Lake compiles the modules it hadn't
# finished again. A compile error fails the step.
#
# Entries often start together. So each compiles in an order of its own; otherwise all of them
# would compile the same modules at the same time.
set -euo pipefail
rounds=(240 300 600 600 720 720 900 900 1200 1200) # seconds; then no limit
part="${PART:-0}" seconds="${rounds[${PART:-0}]:-0}" here="$(dirname "$0")"
echo "PART=$((part + 1))" >> "${GITHUB_ENV:-/dev/null}"
share() { timeout 150 python3 "$here/queue-cache.py" "$@" || echo ">> queue-cache.py $1 failed" >&2; }
# What is compiled doesn't get to see the token.
build() { env -u GH_TOKEN timeout -k 20 "$left" lake build "$@"; }

share get
rc=0 left=$seconds
if [ "$seconds" != 0 ]; then
  mapfile -t modules < <(share order)
  if [ ${#modules[@]} -gt 0 ]; then
    build "${modules[@]}" || rc=$?
    left=$((seconds > SECONDS ? seconds - SECONDS : 1))
  fi
fi
[ "$rc" != 0 ] || build || rc=$? # all targets, with nothing left to compile but what `order` didn't know
case $rc in
  0) share record; echo "BUILT=true" >> "${GITHUB_ENV:-/dev/null}" ;;
  124 | 137) # Without a limit, something else stopped the build, such as a lack of memory.
    [ "$seconds" != 0 ] || exit "$rc"
    echo ">> not everything is built yet" ;;
  *) exit "$rc" ;;
esac
rm -rf /tmp/queue-modules
share put /tmp/queue-modules
