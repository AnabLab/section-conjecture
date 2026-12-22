#!/usr/bin/env bash
# Upload the build outputs of the dependency modules that this project imports
# as GitHub release assets, under the release tag `deps-<key>` with <key> from
# scripts/cache-key.sh. Mathlib is left out: `lake exe cache get` brings it.
#
#   scripts/cache-put.sh               pack and upload
#   scripts/cache-put.sh --pack DIR    only pack, into the new directory DIR
#   scripts/cache-put.sh --upload DIR  upload what --pack made
#
# CI does this on main when main imports modules that the cache doesn't have.
# Run it by hand after changing the pins or the patches, once `lake build`
# succeeds. Further modules, not (yet) imported, go to the extra cache; see
# scripts/extra-cache.py. Uploading needs `gh` with write access. Uploading
# again for the same key replaces the assets. Assets are split into parts below
# GitHub's 2 GiB limit.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
repo="${CACHE_REPO:-AnabLab/section-conjecture}"
key="$("$root/scripts/cache-key.sh")"
tag="deps-$key"
cd "$root"

pack() {
  mkdir "$1"
  if [ -n "$(scripts/extra-cache.py missing --main)" ]; then
    echo "some imported modules are not built; run lake build first" >&2; exit 1
  fi
  scripts/extra-cache.py files | tar -cf - -T - | zstd -q -T4 -12 \
    | split -b 1900m -d -a 2 - "$1/deps-$key.tar.zst.part"
  ls -l "$1"
}

upload() {
  if ! gh release view "$tag" --repo "$repo" >/dev/null 2>&1; then
    gh release create "$tag" --repo "$repo" --prerelease --title "Dependency oleans $key" \
      --notes "Build outputs of the dependencies (except Mathlib) for cache key $key.
Fetch with scripts/cache-get.sh. Created $(date -u +%FT%TZ) from $(git rev-parse --short HEAD)."
  fi
  gh release upload "$tag" --repo "$repo" --clobber "$1"/deps-"$key".tar.zst.part*
  # Parts of an earlier, larger upload would damage the archive.
  gh release view "$tag" --repo "$repo" --json assets --jq '.assets[].name' | while read -r name; do
    [ -e "$1/$name" ] || gh release delete-asset "$tag" "$name" --repo "$repo" --yes
  done
  echo ">> uploaded to release $tag"
}

case "${1:-}" in
  --pack) pack "$2" ;;
  --upload) upload "$2" ;;
  "") tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; pack "$tmp/deps"; upload "$tmp/deps" ;;
  *) sed -n '2,8p' "$0" >&2; exit 2 ;;
esac
