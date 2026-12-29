import Lake

open Lake DSL

package SectionConjecture where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

-- Keep Stacks before OAI so that Lake uses OAI's Mathlib pin.
require Stacks from git
  "https://github.com/AxiomMath/Stacks.git" @ "012108f61d7f92a6ffc35ec3f263b6da5d438125"

-- openai/math, pinned to the commit the frozen draft (versions/21-14) cites
-- as \oaicommit. Its Lean package lives in the `lean/` subdirectory and
-- brings Mathlib and the other dependencies in transitively, at its pins.
require OAI from git
  "https://github.com/openai/math.git" @ "25d68c071b4859f800ddbe07a3d51f37830104d2" / "lean"

-- The project's own target (scripts/cache-key.sh ignores what follows).
-- `lake build` builds every file under SectionConjecture/, also those that
-- SectionConjecture.lean doesn't import.
@[default_target]
lean_lib SectionConjecture where
  globs := #[.andSubmodules `SectionConjecture]
