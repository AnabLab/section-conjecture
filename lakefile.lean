import Lake

open Lake DSL

package SectionConjecture where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

-- openai/math, pinned to the commit the frozen draft (versions/21-14) cites
-- as \oaicommit. Its Lean package lives in the `lean/` subdirectory and
-- brings Mathlib and the other dependencies in transitively, at its pins.
require OAI from git
  "https://github.com/openai/math.git" @ "25d68c071b4859f800ddbe07a3d51f37830104d2" / "lean"

@[default_target]
lean_lib SectionConjecture
