#!/usr/bin/env bash
# Apply openai/math's Lean v4.34.1 compatibility patches to this workspace's
# dependency checkouts.
#
# Why: openai/math (package OAI) patches ~27 of its dependencies so they build
# on v4.34.1. Its lakefile does this assuming OAI is the root workspace: the
# pre-resolution patches go to OAI's own .lake/packages, and its post_update
# hook then fails ("iut: Lake resolved an unexpected checkout") when OAI is a
# dependency, before patching anything. So `lake update` here exits 1 after
# writing the manifest, and the checkouts in .lake/packages stay unpatched.
#
# Run after `lake update` (or after Lake has materialized the dependencies).
# Idempotent: already-applied patches are detected and skipped.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
pkgs="$root/.lake/packages"
patches="$pkgs/OAI/lean/patches"
manifest="$root/lake-manifest.json"

[ -d "$patches" ] || { echo "missing $patches; run lake update first" >&2; exit 1; }

status=0
for patch in "$patches"/*-lean4341.patch; do
  label="$(basename "$patch" -lean4341.patch)"
  dir="$pkgs/$label"
  if [ ! -d "$dir" ]; then
    echo "$label: no checkout at $dir" >&2; status=1; continue
  fi
  want="$(python3 -c 'import json,sys
m=json.load(open(sys.argv[1]))
print(next((p["rev"] for p in m["packages"]
            if p["name"].strip("«»")==sys.argv[2]), ""))' "$manifest" "$label")"
  have="$(git -C "$dir" rev-parse HEAD)"
  if [ -n "$want" ] && [ "$want" != "$have" ]; then
    echo "$label: checkout at $have, manifest wants $want" >&2; status=1; continue
  fi
  if git -C "$dir" apply --check --reverse "$patch" 2>/dev/null; then
    echo "$label: already patched"
  elif git -C "$dir" apply --check "$patch" 2>/dev/null; then
    git -C "$dir" apply --whitespace=nowarn "$patch"
    git -C "$dir" apply --check --reverse "$patch"
    echo "$label: patched"
  else
    echo "$label: patch conflicts with local changes" >&2; status=1
  fi
done
exit $status
