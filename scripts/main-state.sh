#!/usr/bin/env bash
# Fetch what CI on main published about main's declarations and open goals (release `check-main`):
#
#   scripts/main-state.sh DIR
#
# A pull request was merged with main as it was when its run began. The newest state may have goals
# that were added since, which would look deleted here. The merge queue compares with the newest
# state. When several pull requests land together, only the last one's state is published. For the
# others, take the newest state before them: goals that were added in between just look new.
# For CI only. Never let missing locks turn a failed download into a request for review.
set -euo pipefail
dir="${1%/}"
rm -rf -- "$dir"
tmp="$(mktemp -d "$dir.XXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT

fail() {
  echo "::error::Could not fetch a complete check-main state for $state. Retry this run." >&2
  exit 1
}

state=check.tar.gz
# Pull requests still use their own base. A group wants the latest verified
# bundle. Older installations and the first deployment use the public link.
if [ "$GITHUB_EVENT_NAME" = merge_group ] && [ -n "${GH_TOKEN:-}" ]; then
  mkdir "$tmp/state"
  if python3 "$(dirname "$0")/main_bundle.py" read "$tmp/state"; then
    mv "$tmp/state" "$dir"
    exit 0
  fi
  # The public archive is also available during API outages and rate limits.
  rm -rf -- "$tmp/state"
fi
if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
  base="$(git rev-parse HEAD^1)"
  state="check-$base.tar.gz"
fi
# The public URL works even when the shared token has used up its REST quota.
public() {
  local code delay retries=3
  for delay in 0 2 4 8; do
    if (( delay )); then sleep "$delay" || return 1; fi
    code="$(curl -fsSL --retry "$retries" --connect-timeout 15 --max-time 90 -w '%{http_code}' \
      -o "$tmp/archive" "https://github.com/$GITHUB_REPOSITORY/releases/download/check-main/$state")" && return 0
    # --clobber removes the floating asset before uploading its replacement. A missing
    # versioned asset is normal for a PR and should go straight to the parent lookup.
    [[ $? == 22 && "$code" == 404 && "$state" == check.tar.gz ]] || return 1
    retries=0
  done
  return 1
}
if ! public; then
  requested="$state"
  if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
    gh release view check-main --repo "$GITHUB_REPOSITORY" --json assets --jq '.assets[].name' \
      | sed -nE 's/^check-([0-9a-f]{40})\.tar\.gz$/\1/p' > "$tmp/published" || fail
    [ -s "$tmp/published" ] || fail
    if ! grep -qxF "$base" "$tmp/published"; then
      # Main can advance by dozens of commits between publications. Get only commit objects
      # in a separate repository, leaving CI's depth-two checkout as it was.
      git init -q --bare "$tmp/history"
      git -C "$tmp/history" fetch -q --no-tags --depth=200 --filter=tree:0 \
        "$(git remote get-url origin)" "$base" || fail
      commit="$(git -C "$tmp/history" rev-list --first-parent --max-count=200 FETCH_HEAD \
        | grep -xFf "$tmp/published" | sed -n '1p')" || fail
      state="check-$commit.tar.gz"
    fi
  fi
  if [ "$state" = "$requested" ] || ! public; then
    gh release download check-main --repo "$GITHUB_REPOSITORY" --pattern "$state" --output - > "$tmp/archive" || fail
  fi
fi

# Extract only after a successful download. A failed attempt may have written part of an archive.
mkdir "$tmp/state"
tar -xzf "$tmp/archive" -C "$tmp/state" tasks.lock decls.lock main.sha || fail
for file in main.sha tasks.lock decls.lock; do
  [[ -f "$tmp/state/$file" && ! -L "$tmp/state/$file" ]] || fail
done
sha="$(<"$tmp/state/main.sha")"
[[ "$sha" =~ ^[0-9a-f]{40}$ && -s "$tmp/state/decls.lock" ]] || fail
if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
  [[ "$state" == "check-$sha.tar.gz" ]] || fail
  echo "merged with main at $base, comparing with $state"
fi
mv "$tmp/state" "$dir"
