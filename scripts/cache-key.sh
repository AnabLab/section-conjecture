#!/usr/bin/env bash
# Keep the key of the existing dependency cache. The project's own target
# doesn't affect dependencies. Stacks uses OAI's Mathlib and goes in the
# extra cache, so adding it doesn't invalidate any existing module.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
{ cat "$root/lean-toolchain"
  sed -e '/^-- Keep Stacks before OAI/,/^$/d' -e '/^-- The project.s own target/,$d' "$root/lakefile.lean"
  printf '%s\n' '@[default_target]' 'lean_lib SectionConjecture'
  sed '/^  {"url": "https:\/\/github.com\/AxiomMath\/Stacks.git",$/,/},$/d' "$root/lake-manifest.json"
  cat "$root/scripts/patch-oai-deps.sh"; } | sha256sum | cut -c1-16
