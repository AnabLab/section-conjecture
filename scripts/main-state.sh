#!/usr/bin/env bash
# Fetch what CI on main published about main's declarations and open goals (release `check-main`):
#
#   scripts/main-state.sh DIR
#
# A pull request was merged with main as it was when its run began. The newest state may have goals
# that were added since, which would look deleted here. The merge queue compares with the newest
# state. When several pull requests land together, only the last one's state is published. For the
# others, take the newest state before them: goals that were added in between just look new.
# For CI only. Needs `gh`; exits 0 also if there is nothing to fetch.
set -uo pipefail
dir="$1"
rm -rf "$dir"; mkdir -p "$dir"
published() {
  gh release download check-main --repo "$GITHUB_REPOSITORY" --pattern "$1" --output - \
    | tar -xzf - -C "$dir"
}
state=check.tar.gz
if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
  base="$(git rev-parse HEAD^1)"
  names="$(gh release view check-main --repo "$GITHUB_REPOSITORY" --json assets --jq '.assets[].name' || true)"
  c="$base" # Then the commit that main was at before, and so on: always the first parent.
  for _ in $(seq 30); do
    if grep -qxF "check-$c.tar.gz" <<< "$names"; then state="check-$c.tar.gz"; break; fi
    c="$(gh api "repos/$GITHUB_REPOSITORY/git/commits/$c" --jq '.parents[0].sha')" || break
  done
  echo "merged with main at $base, comparing with $state"
fi
published "$state" || published check.tar.gz || echo "nothing published for main yet"
