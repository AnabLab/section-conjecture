#!/usr/bin/env bash
# Print the key of the dependency build cache. It changes whenever the
# toolchain, the lakefile, the dependency pins or the dependency patch
# script change, i.e. whenever the dependency oleans could differ.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cat "$root/lean-toolchain" "$root/lakefile.lean" "$root/lake-manifest.json" \
  "$root/scripts/patch-oai-deps.sh" | sha256sum | cut -c1-16
