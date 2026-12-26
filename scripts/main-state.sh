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
if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
  base="$(git rev-parse HEAD^1)"
  state="check-$base.tar.gz"
fi
# The public URL works even when the shared token has used up its REST quota.
if ! curl -fsSL --retry 3 --connect-timeout 15 --max-time 90 -o "$tmp/archive" \
    "https://github.com/$GITHUB_REPOSITORY/releases/download/check-main/$state"; then
  if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
    names="$(gh release view check-main --repo "$GITHUB_REPOSITORY" --json assets --jq '.assets[].name' \
      | grep -E '^check-[0-9a-f]{40}\.tar\.gz$')" || fail
    c="$base" # Always the first parent. Never silently substitute a newer main.
    for i in {1..30}; do
      state="check-$c.tar.gz"
      if grep -qxF "$state" <<< "$names"; then break; fi
      [ "$i" != 30 ] || fail
      c="$(gh api "repos/$GITHUB_REPOSITORY/git/commits/$c" --jq '.parents[0].sha')" || fail
      [[ "$c" =~ ^[0-9a-f]{40}$ ]] || fail
    done
  fi
  gh release download check-main --repo "$GITHUB_REPOSITORY" --pattern "$state" --output - > "$tmp/archive" || fail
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
