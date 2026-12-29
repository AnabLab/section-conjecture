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
    # #2661 also renamed the HProjective predicate. Reapply the narrower
    # patch only over that exact version of the file, leaving edits alone.
    if [ "$name" = Stacks ] &&
       [ "$f" = StacksFrontier/AlgebraicGeometry/HProjective/QuasiProjectiveOfHQuasiProjective.lean ] &&
       [ -f "$dir/$f" ] && [ ! -L "$dir/$f" ] &&
       [ "$(git -C "$dir" hash-object --no-filters "$f")" = 1c2c75b13e161b7725dfdbe9f3c3424b08945515 ] &&
       [ "$(git -C "$dir" rev-parse "HEAD:$f")" = 4aab6f97a4289efb0735a68055094af61a1cecef ]; then
      git -C "$dir" restore --source=HEAD --worktree -- "$f"
    fi
    git -C "$dir" apply --check --reverse --include="$f" "$patch" 2>/dev/null \
      || git -C "$dir" apply --whitespace=nowarn --include="$f" "$patch" \
      || echo ">> ${patch##*/} doesn't apply to $f, which has other changes" >&2
  done < <(sed -n 's#^+++ b/##p' "$patch")
done
