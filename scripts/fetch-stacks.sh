#!/usr/bin/env bash
# Before the first Lake command, get just the Stacks sources we support.
# A regular Lake clone needs about 1.6 GB. Leave existing clones alone.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
dir="$root/.lake/packages/Stacks"
paths="$root/scripts/Stacks-sources.txt"
marker="$dir/.git/section-conjecture-sparse"
if [ ! -e "$dir/.git" ]; then
  git init -q "$dir"
  touch "$marker"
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
if ! git rev-parse --verify HEAD >/dev/null 2>&1; then
  git fetch -q --depth=1 --filter=blob:none --no-tags origin "$rev"
  git sparse-checkout set --no-cone --stdin < "$paths"
  git checkout -q --detach "$rev"
elif ! cmp -s .git/info/sparse-checkout "$paths"; then
  git sparse-checkout set --no-cone --stdin < "$paths"
fi
