#!/usr/bin/env bash
# One round of a build in the merge queue. Each run takes over what the others
# compiled, compiles in its own order and shares the result. PART counts rounds.
# Only a successful untargeted lake build sets BUILT=true.
set -euo pipefail
rounds=(240 300 600 600 720 720 900 900 1200 1200) # seconds; then no limit
part="${PART:-0}" seconds="${rounds[${PART:-0}]:-0}" here="$(dirname "$0")"
# Allow one long retry per job. A productive retry returns to the schedule.
# Never shorten the final unlimited round.
if (( seconds )) && [[ ${QUEUE_RETRY_PART:-} == "$part" ]]; then seconds=3600; fi
if [[ ${QUEUE_UNTIMED:-} == true ]]; then seconds=0; fi
echo "PART=$((part + 1))" >> "${GITHUB_ENV:-/dev/null}"
share() {
  timeout 150 python3 "$here/queue-cache.py" "$@" || { echo ">> queue-cache.py $1 failed" >&2; return 1; }
}

# get and put both save the cumulative set of modules this run can share.
# Take the baseline after imports from other entries, before Lake starts.
shared_count() {
  python3 -I -c '
import json, sys
with open(sys.argv[1]) as f:
    new = json.load(f)["new"]
if isinstance(new, dict):
    print(len(new))
' "$here/../.lake/build/modules.json" 2>/dev/null
}

# Keep the token out of the toolchain, including the prefix lookup.
without_token=(env -u GH_TOKEN -u GITHUB_TOKEN)
wrap() {
  local prefix
  prefix=$("${without_token[@]}" lean --print-prefix) &&
    [[ "$prefix" = /* && -x "$prefix/bin/lean" && -x "$here/queue-lean.sh" ]] &&
    mkdir "$tools/bin" &&
    ln -s "$prefix"/{lib,include,share,src} "$tools/" &&
    ln -s "$prefix"/bin/* "$tools/bin/" &&
    ln -sfn "$(realpath "$here/queue-lean.sh")" "$tools/bin/lean" &&
    wrapper=(LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT="$tools" QUEUE_LEAN="$prefix/bin/lean" QUEUE_STOP="$stop")
}

# The deadline is common to the ordered pass and the untargeted build.
# A hung compiler gets at most seven extra minutes. Without a wrapper
# keep the old timeout. The last round runs plain Lake without a limit.
build() {
  local left=0 status=0
  if (( seconds )); then
    left=$((stop + grace - EPOCHSECONDS))
    if (( left <= 0 )); then return 124; fi
  fi
  "${without_token[@]}" "${wrapper[@]}" timeout -k 20 "$left" lake build "$@" || status=$?
  if [ "${#wrapper[@]}" -gt 0 ]; then
    if [ -e "$tools/failed" ]; then echo ">> compilation failed" >&2; return 1; fi
    if [ -e "$tools/deferred" ] && (( status == 1 || status == 0 )); then
      echo ">> deferred modules (compiler exit 75) will resume in the next round"
      return 124
    fi
  fi
  return "$status"
}

before=
if share get && (( seconds )); then before=$(shared_count) || before=; fi
rc=0 grace=0 wrapper=()
if (( seconds )); then
  mapfile -t modules < <(share order || :)
  stop=$((EPOCHSECONDS + seconds))
  if tools=$(mktemp -d); then
    trap 'rm -rf -- "$tools"' EXIT
    if wrap; then grace=420; fi
  fi
  if [ ${#modules[@]} -gt 0 ]; then build "${modules[@]}" || rc=$?; fi
fi
if [ "$rc" = 0 ]; then build || rc=$?; fi
case $rc in
  0) share record || :; echo "BUILT=true" >> "${GITHUB_ENV:-/dev/null}" ;;
  124 | 137)
    [ "$seconds" != 0 ] || exit "$rc"
    echo ">> not everything is built yet" ;;
  *) if (( seconds )); then echo ">> added modules: unknown (build failed)"; fi
     exit "$rc" ;;
esac
rm -rf /tmp/queue-modules
added=unknown
if share put /tmp/queue-modules && [[ -n $before ]] && after=$(shared_count) && [[ -n $after ]]; then
  if (( after >= before )); then added=$((after - before)); fi
fi
if (( seconds )); then echo ">> added modules: $added (round budget ${seconds}s)"; fi

# Two busy compilers can easily add very little in the short opening rounds.
# Keep PART unique for uploads. Only skip the remaining deadlines if the
# hour-long retry itself stalls, with both snapshots available each time.
if (( rc == 124 && seconds >= 600 && part + 1 < ${#rounds[@]} )) && [[ $added == [01] ]]; then
  if [[ -z ${QUEUE_RETRY_PART:-} ]]; then
    echo ">> little progress, allowing one hour next round"
    echo "QUEUE_RETRY_PART=$((part + 1))" >> "${GITHUB_ENV:-/dev/null}"
  elif [[ $QUEUE_RETRY_PART == "$part" ]]; then
    echo ">> retry stalled, next round has no time limit"
    echo "QUEUE_UNTIMED=true" >> "${GITHUB_ENV:-/dev/null}"
  fi
fi
