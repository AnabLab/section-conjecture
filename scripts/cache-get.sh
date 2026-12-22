#!/usr/bin/env bash
# Download and unpack the dependency build outputs for the current cache key
# (scripts/cache-key.sh) from the GitHub release `deps-<key>`.
#
#   scripts/cache-get.sh
#
# Use after Lake has fetched the dependencies (`lake exe cache get`, which
# also brings Mathlib's oleans) and after scripts/patch-oai-deps.sh. Uses
# `gh` if it is authenticated, otherwise anonymous downloads (public repo).
# If there is no cache for the key, it says so and exits 0; `lake build`
# then builds the dependencies from source.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
repo="${CACHE_REPO:-adamtopaz/section-conjecture}"
key="$("$root/scripts/cache-key.sh")"
tag="deps-$key"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

if command -v gh >/dev/null && gh auth status >/dev/null 2>&1; then
  if ! gh release download "$tag" --repo "$repo" --pattern "deps-$key.tar.zst.part*" \
      --dir "$tmp" 2>/dev/null; then
    echo ">> no dependency cache for key $key; dependencies will build from source"
    exit 0
  fi
else
  urls="$(curl -fsSL "https://api.github.com/repos/$repo/releases/tags/$tag" 2>/dev/null \
    | python3 -c 'import json,sys
for a in json.load(sys.stdin).get("assets", []): print(a["browser_download_url"])' || true)"
  if [ -z "$urls" ]; then
    echo ">> no dependency cache for key $key (or no access); dependencies will build from source"
    exit 0
  fi
  for u in $urls; do curl -fsSL -o "$tmp/$(basename "$u")" "$u"; done
fi
cat "$tmp"/deps-"$key".tar.zst.part* | zstd -q -d | tar -xf - -C "$root"
echo ">> unpacked dependency cache $key"
