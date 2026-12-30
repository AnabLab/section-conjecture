#!/usr/bin/env bash
# Download and unpack build outputs of the dependencies from GitHub releases:
# the dependency cache `deps-<key>` with what main imports, and, if a file here
# imports more, the parts of the extra cache `deps-extra-<key>` that contain it
# (see scripts/extra-cache.py). <key> comes from scripts/cache-key.sh.
#
#   scripts/cache-get.sh
#   scripts/cache-get.sh --file FILE.lean   # only direct Mathlib and Lean imports
#
# Use after Lake has fetched the dependencies (`lake exe cache get`, which
# also brings Mathlib's oleans) and after scripts/patch-oai-deps.sh. Run it
# again when you import a dependency module for the first time. Uses authenticated
# `gh` locally when available. CI uses public release URLs. What no cache has, `lake
# build` builds from source; the script says how much that is and exits 0. It
# also patches TauCeti and Stacks. If build outputs are damaged, delete
# .lake/deps-cache-key first, so that everything is fetched again.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
if [ "$#" -gt 0 ]; then
  if [ "$#" = 2 ] && [ "$1" = --file ]; then
    exec python3 "$root/scripts/first-file.py" "$2"
  fi
  echo "Usage: scripts/cache-get.sh [--file FILE.lean]" >&2
  exit 2
fi
repo="${CACHE_REPO:-AnabLab/section-conjecture}"
key="$("$root/scripts/cache-key.sh")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
gh=""
# One REST request per asset can exhaust the token shared with review and
# publishing. The public release URLs use the same archives and no token.
if [ -z "${GITHUB_ACTIONS:-}" ] && command -v gh >/dev/null && gh auth status >/dev/null 2>&1; then
  gh=yes
fi

# fetch TAG FILE...: download release assets to $tmp.
fetch() {
  local tag="$1" f patterns=(); shift
  if [ -n "$gh" ]; then
    for f in "$@"; do patterns+=(--pattern "$f"); done
    gh release download "$tag" --repo "$repo" --dir "$tmp" "${patterns[@]}" 2>/dev/null
  else
    for f in "$@"; do
      curl -fsSL --retry 3 --connect-timeout 15 -o "$tmp/$f" "https://github.com/$repo/releases/download/$tag/$f" 2>/dev/null \
        || { rm -f "$tmp/$f"; return 1; }
    done
  fi
}

# Older archives include Lake's per-module setup files. These can take
# tens of GiB and Lake generates them afresh when compiling a module.
unpack() {
  cat "$tmp/$1"* | zstd -q -d | tar --exclude='*.setup.json' -xf - -C "$root" || return 1
  rm "$tmp/$1"*
}

# An existing checkout can pick up the Stacks pin with git pull. Materialize
# the source before looking for imports or unpacking files into its directory.
"$root/scripts/fetch-stacks.sh" 2>/dev/null \
  || echo ">> could not fetch Stacks sources; Lake will fetch the dependency" >&2
"$root/scripts/patch-compat.sh" TauCeti Stacks

# The dependency cache is large: don't fetch it again while it is the same.
base="deps-$key.tar.zst.part" stamp="$root/.lake/deps-cache-key"
version="$key $(curl -fsSIL "https://github.com/$repo/releases/download/deps-$key/${base}00" \
  2>/dev/null | tr -d '\r' | awk 'tolower($1) == "etag:" {e = $2} END {print e}' || true)"
# While CI replaces the cache, its parts can be missing or not fit together for
# a moment. Then try again, because building everything takes hours.
fetch_base() {
  local try n
  for try in 1 2 3 4 5; do
    if fetch "deps-$key" "${base}00"; then
      n=1
      while fetch "deps-$key" "$base$(printf %02d "$n")"; do n=$((n + 1)); done
      if cat "$tmp/$base"* | zstd -q -t; then return 0; fi
      rm "$tmp/$base"*
    elif ! curl -fsSIL -o /dev/null "https://github.com/$repo/releases/tag/deps-$key" 2>/dev/null; then
      return 1
    fi
    echo ">> the dependency cache can't be downloaded; attempt $try of 5" >&2
    [ "$try" = 5 ] || sleep "${CACHE_RETRY_SECONDS:-45}"
  done
  return 1
}
# Fetch from the extra cache what this checkout imports and lacks. Sets `missing`.
fetch_extra() {
  local parts=() part stem
  missing="$(python3 "$root/scripts/extra-cache.py" missing)"
  if [ -n "$missing" ] && { [ -f "$tmp/extra-index.json" ] || fetch "deps-extra-$key" extra-index.json; }; then
    # Not mapfile: the bash of macOS is too old for it.
    # An empty line means that no archive has any of the missing modules.
    while IFS= read -r part; do if [ -n "$part" ]; then parts+=("$part"); fi; done \
      < <(python3 "$root/scripts/extra-cache.py" assets "$tmp/extra-index.json")
    if [ "${#parts[@]}" -gt 0 ]; then
      echo ">> fetching ${#parts[@]} archives with further modules"
      fetch "deps-extra-$key" "${parts[@]}" || return 1
      for stem in $(printf '%s\n' "${parts[@]}" | sed 's/[0-9]*$//' | sort -u); do
        unpack "$stem" || return 1
      done
    fi
    missing="$(python3 "$root/scripts/extra-cache.py" missing)"
  fi
}

# Stacks is only in the extra cache. Fetching a newer base cannot supply it.
missing_base() { grep -Ev '^(Stacks(Core|Frontier)?(\.|$)|$)' <<< "$missing" || true; }

# This project's own compiled modules. CI has its own copy, and a failure here only
# means that `lake build` has more to do.
project_build() {
  [ -n "${GITHUB_ACTIONS:-}" ] || python3 "$root/scripts/project-cache.py" \
    || echo ">> could not fetch the project's compiled modules; lake build will build them" >&2
}

# With an earlier version of the same cache here, the few modules that are new
# are most likely in the extra cache, which takes seconds instead of minutes.
# CI also accepts up to CACHE_BUILD_AT_MOST modules that `lake build` then compiles.
if [ "$(cut -d' ' -f1 "$stamp" 2>/dev/null)" = "$key" ] \
    && [ "$(cat "$stamp")" != "$version" ] && fetch_extra \
    && [ "$(missing_base | wc -l)" -le "${CACHE_BUILD_AT_MOST:-0}" ]; then
  if [ -z "$missing" ]; then
    echo ">> all dependency modules are here; the newer dependency cache isn't needed"
  else
    echo ">> lake build will build $(wc -l <<< "$missing") dependency modules; that is faster" \
      "than fetching the newer dependency cache"
  fi
  project_build
  exit 0
fi
if [ "$(cat "$stamp" 2>/dev/null)" = "$version" ]; then
  echo ">> dependency cache $key is already unpacked"
elif fetch_base; then
  rm -f "$stamp"
  unpack "$base"
  echo "$version" > "$stamp"
  echo ">> unpacked dependency cache $key"
else
  echo ">> no dependency cache for key $key"
fi
# CI looks for this line and then completes the base cache. Stacks stays in
# the extra cache even after main imports it.
missing="$(python3 "$root/scripts/extra-cache.py" missing)"
if [ -n "$(missing_base)" ]; then
  echo ">> the dependency cache lacks modules that this checkout imports"
fi
fetch_extra
if [ -n "$missing" ]; then
  echo ">> $(wc -l <<< "$missing") dependency modules are in no cache; lake build will build them"
fi
project_build
