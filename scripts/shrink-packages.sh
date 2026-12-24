#!/usr/bin/env bash
# Make the dependency checkouts small enough for the CI cache: drop git
# history (keeping the checked-out commit), Mathlib's own modules, which
# `lake exe cache get` brings back (the program itself stays, so that no run has
# to compile it), and Lake's setup files. Lake writes such a
# file whenever it compiles a module and never reads it afterwards, but they are
# most of the data (about 60 of 69 GB). For CI only; it deletes data.
#
#   scripts/shrink-packages.sh PACKAGES_DIR
set -euo pipefail
cd "$1"
rm -rf mathlib/.lake/build/{lib/lean,ir}/Mathlib{,.*}
find . -path '*/.lake/build/*' -name '*.setup.json' -delete
shrink() {
  local rev url
  rev="$(git -C "$1" rev-parse HEAD)"
  [ "$(git -C "$1" rev-list --count HEAD)" -gt 1 ] || return 0
  url="$(git -C "$1" remote get-url origin)"
  # A fresh one-commit clone of the same revision replaces the history; the
  # index and the (patched) working tree stay as they are.
  git init -q --bare "$1/.git-small"
  git -C "$1/.git-small" fetch -q --depth 1 "$url" "$rev"
  rm -rf "$1/.git/objects"
  mv "$1/.git-small/objects" "$1/.git/objects"
  mv "$1/.git-small/shallow" "$1/.git/shallow"
  rm -rf "$1/.git-small" "$1/.git/packed-refs" "$1/.git/refs" "$1/.git/logs"
  mkdir -p "$1/.git/refs/heads"
  git -C "$1" checkout -q --detach "$rev"
  [ "$(git -C "$1" rev-parse HEAD)" = "$rev" ]
}
export -f shrink
printf '%s\0' */ | xargs -0 -P 8 -I{} bash -euo pipefail -c 'shrink "$1"' _ {}
du -sh .
