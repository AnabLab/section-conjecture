#!/usr/bin/env bash
# Upload the build outputs of all dependencies except Mathlib (which comes
# from `lake exe cache get`) as GitHub release assets, under the release tag
# `deps-<key>` with <key> from scripts/cache-key.sh.
#
#   scripts/cache-put.sh
#
# Run it after building the dependencies you want cached (for example the
# whole project, or extra openai/math modules on a droplet). Needs `gh` with
# write access to the repository. Re-running for the same key replaces the
# assets. Assets are split into parts below GitHub's 2 GiB limit.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
repo="${CACHE_REPO:-adamtopaz/section-conjecture}"
key="$("$root/scripts/cache-key.sh")"
tag="deps-$key"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

cd "$root"
mapfile -t dirs < <(find .lake/packages -type d -path '*/.lake/build' -prune \
  ! -path '.lake/packages/mathlib/*' | sort)
[ "${#dirs[@]}" -gt 0 ] || { echo "no dependency builds found" >&2; exit 1; }
printf '>> caching %s\n' "${dirs[@]}"
tar -cf - "${dirs[@]}" | zstd -q -T4 -12 \
  | split -b 1900m -d -a 2 - "$tmp/deps-$key.tar.zst.part"
ls -l "$tmp"

if ! gh release view "$tag" --repo "$repo" >/dev/null 2>&1; then
  gh release create "$tag" --repo "$repo" --prerelease --title "Dependency oleans $key" \
    --notes "Build outputs of the dependencies (except Mathlib) for cache key $key.
Fetch with scripts/cache-get.sh. Created $(date -u +%FT%TZ) from $(git rev-parse --short HEAD)."
fi
gh release upload "$tag" --repo "$repo" --clobber "$tmp"/deps-"$key".tar.zst.part*
echo ">> uploaded to release $tag"
