#!/usr/bin/env bash
# Adapt dependencies to our Mathlib. Called by cache-get.sh and by CI
# before it follows imports in the patched sources.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
for name in "$@"; do
  dir="$root/.lake/packages/$name" patch="$root/scripts/$name-compat.patch"
  [ -e "$dir/.git" ] || continue
  if git -C "$dir" apply --check --reverse "$patch" 2>/dev/null ||
     git -C "$dir" apply --whitespace=nowarn "$patch" 2>/dev/null; then
    continue
  fi
  # An older patch may have been applied already. Try one file at a time,
  # preserving contributors' local changes on conflict.
  while IFS= read -r f; do
    git -C "$dir" apply --check --reverse --include="$f" "$patch" 2>/dev/null \
      || git -C "$dir" apply --whitespace=nowarn --include="$f" "$patch" \
      || echo ">> ${patch##*/} doesn't apply to $f, which has other changes" >&2
  done < <(sed -n 's#^+++ b/##p' "$patch")
done
