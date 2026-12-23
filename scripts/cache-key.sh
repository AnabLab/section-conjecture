#!/usr/bin/env bash
# Print the key of the dependency build cache. It changes whenever the
# toolchain, the lakefile, the dependency pins or the dependency patch
# script change, i.e. whenever the dependency oleans could differ. The
# project's own target at the end of the lakefile doesn't matter. In its place
# stands its first version, so that existing caches keep their keys.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
{ cat "$root/lean-toolchain"
  sed '/^-- The project.s own target/,$d' "$root/lakefile.lean"
  printf '%s\n' '@[default_target]' 'lean_lib SectionConjecture'
  cat "$root/lake-manifest.json" "$root/scripts/patch-oai-deps.sh"; } | sha256sum | cut -c1-16
