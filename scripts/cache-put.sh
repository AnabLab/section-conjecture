#!/usr/bin/env bash
# Upload the build outputs of the dependency modules that this project imports
# as GitHub release assets, under the release tag `deps-<key>` with <key> from
# scripts/cache-key.sh. Mathlib comes from `lake exe cache get`. Stacks stays
# in the extra cache even when main starts importing it.
#
#   scripts/cache-put.sh               pack and upload
#   scripts/cache-put.sh --pack DIR    only pack, into the new directory DIR
#   scripts/cache-put.sh --upload DIR  upload what --pack made
#   scripts/cache-put.sh --extra DIR   upload an extra cache that
#                                      `scripts/extra-cache.py pack` made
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
  if [ -n "$(scripts/extra-cache.py missing)" ]; then
    echo "some imported modules are not built; run lake build first" >&2; exit 1
  fi
  scripts/extra-cache.py files0 | tar -cf - --null -T - | zstd -q -T4 -12 \
    | split -b 1900m -d -a 2 - "$1/deps-$key.tar.zst.part"
  (cd "$1" && sha256sum deps-* > SHA256SUMS && ls -l && cat SHA256SUMS)
}

# replace_assets TAG FILE...: upload the files under other names first, and only
# then delete the old assets and rename the new ones. `gh release upload
# --clobber` would delete an old asset before it uploads the new one, and
# downloads would fail in those minutes. An incomplete upload replaces nothing.
replace_assets() {
  local tag="$1" new f name old ids; shift
  new="$(mktemp -d)"
  for f in "$@"; do ln -s "$(realpath "$f")" "$new/new-${f##*/}"; done
  gh release upload "$tag" --repo "$repo" --clobber "$new"/new-*
  rm -r "$new"
  gh release view "$tag" --repo "$repo" --json assets --jq '.assets[] | "\(.name) \(.size)"' > "$new.sizes"
  for f in "$@"; do
    grep -qxF "new-${f##*/} $(stat -L -c %s "$f")" "$new.sizes" \
      || { echo "the upload of ${f##*/} is incomplete; keeping the old assets" >&2; return 1; }
  done
  rm "$new.sizes"
  ids="$(gh api "repos/$repo/releases/tags/$tag" --jq .id)"
  ids="$(gh api --paginate "repos/$repo/releases/$ids/assets" --jq '.[] | "\(.name) \(.id)"')"
  for f in "$@"; do
    name="${f##*/}"
    old="$(awk -v n="$name" '$1 == n {print $2}' <<< "$ids")"
    [ -z "$old" ] || gh api -X DELETE "repos/$repo/releases/assets/$old"
    gh api -X PATCH "repos/$repo/releases/assets/$(awk -v n="new-$name" '$1 == n {print $2}' <<< "$ids")" \
      -f name="$name" --silent
  done
}

# What `pack` made has to arrive here complete: on 2026-12-24 a download of the packed
# cache stopped early without an error, and the broken archive replaced a good one.
upload() {
  if ! (cd "$1" && sha256sum --check --strict SHA256SUMS); then
    echo "$1 is not what --pack made; nothing uploaded" >&2; exit 1
  fi
  if ! gh release view "$tag" --repo "$repo" >/dev/null 2>&1; then
    gh release create "$tag" --repo "$repo" --prerelease --title "Dependency oleans $key" \
      --notes "Build outputs of the dependencies (except Mathlib) for cache key $key.
Fetch with scripts/cache-get.sh. Created $(date -u +%FT%TZ) from $(git rev-parse --short HEAD)."
  fi
  replace_assets "$tag" "$1"/deps-"$key".tar.zst.part*
  # Parts of an earlier, larger upload would damage the archive.
  gh release view "$tag" --repo "$repo" --json assets --jq '.assets[].name' | while read -r name; do
    [ -e "$1/$name" ] || gh release delete-asset "$tag" "$name" --repo "$repo" --yes
  done
  echo ">> uploaded to release $tag"
}

# The index goes last and old archives are deleted after it, so that everyone
# finds a complete set at any time. Archives that are there already are skipped.
upload_extra() {
  local extra="deps-extra-$key" tmp_list
  tmp_list="$(mktemp)"
  if ! gh release view "$extra" --repo "$repo" >/dev/null 2>&1; then
    gh release create "$extra" --repo "$repo" --prerelease --title "Further dependency oleans $key" \
      --notes "Compiled dependency modules that main doesn't import, in groups, for cache key $key.
scripts/cache-get.sh fetches the groups that a checkout needs; see scripts/extra-cache.py."
  fi
  gh release view "$extra" --repo "$repo" --json assets \
    --jq '.assets[] | select(.state == "uploaded") | "\(.size) \(.name)"' | sort > "$tmp_list"
  (cd "$1" && stat -c '%s %n' extra-[0-9]*.part*) | sort | comm -23 - "$tmp_list" \
    | cut -d' ' -f2- | sed "s#^#$1/#" | tr '\n' '\0' \
    | xargs -0 -r -n 20 -P 4 gh release upload "$extra" --repo "$repo" --clobber
  replace_assets "$extra" "$1/extra-index.json"
  gh release view "$extra" --repo "$repo" --json assets --jq '.assets[].name' | while read -r name; do
    [ -e "$1/$name" ] || gh release delete-asset "$extra" "$name" --repo "$repo" --yes
  done
  rm -f "$tmp_list"
  echo ">> uploaded to release $extra"
}

case "${1:-}" in
  --pack) pack "$2" ;;
  --upload) upload "$2" ;;
  --extra) upload_extra "$2" ;;
  "") tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; pack "$tmp/deps"; upload "$tmp/deps" ;;
  *) sed -n '2,10p' "$0" >&2; exit 2 ;;
esac
