#!/usr/bin/env bash
# Before the first Lake command, get just the Stacks sources we support.
# A regular Lake clone needs about 1.6 GB. Leave existing clones alone.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
dir="$root/.lake/packages/Stacks"
paths="$root/scripts/Stacks-sources.txt"
marker="$dir/.git/section-conjecture-sparse"

# On a failed first fetch leave the directory free for Lake to clone.
cleanup() {
  if [ -f "$marker" ] && ! git -C "$dir" rev-parse --verify HEAD >/dev/null 2>&1; then
    rm -rf "$dir"
  fi
}
if [ ! -e "$dir" ]; then
  git init -q "$dir"
  touch "$marker"
  trap cleanup EXIT
elif [ ! -f "$marker" ]; then
  exit 0
fi

read -r url rev < <(python3 - "$root/lake-manifest.json" <<'PY'
import json, sys
p = next(p for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "Stacks")
print(p["url"], p["rev"])
PY
)
cd "$dir"
if ! git remote get-url origin >/dev/null 2>&1; then
  git remote add origin "$url"
  git config remote.origin.promisor true
  git config remote.origin.partialclonefilter blob:none
fi
head="$(git rev-parse --verify HEAD 2>/dev/null || true)"
if [ "$head" = "$rev" ] && cmp -s "$marker" "$paths"; then
  exit 0
fi
# Git 2.34 (Ubuntu 22.04) lacks sparse-checkout set --no-cone.
git config core.sparseCheckout true
mkdir -p .git/info
cp "$paths" .git/info/sparse-checkout
if [ "$head" != "$rev" ]; then
  git fetch -q --depth=1 --filter=blob:none --no-tags origin "$rev"
  git checkout -q --detach "$rev"
else
  git read-tree -mu HEAD
fi
cp "$paths" "$marker"
