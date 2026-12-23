import SectionConjecture.Inputs.LogBound.Tate

/-!
# Phase 2: Bogomolov's theorem on homotheties

Proves the input `ClassicalInputs.logarithm.scalar`. See `blueprint/Phase2.md`.
-/

namespace SectionConjecture.Phase2

/-- **Large, needs further decomposition.** Phase 2. Bogomolov's theorem: for an abelian
variety `A` over a number field `F` and a prime `ℓ`, the image of `Gal(K/F)` acting on the
Tate module `T_ℓ A` contains the homotheties `1 + ℓ^b` for all sufficiently large `b`.
F. A. Bogomolov, *Points of finite order on an abelian variety*, Izv. Akad. Nauk SSSR 44
(1980), §2, Theorem 3; also *Sur l'algébricité des représentations ℓ-adiques*,
C. R. Acad. Sci. Paris 290 (1980). The docstring of `LogBound.FixedField.Bogomolov` says what
the dependencies lack. -/
theorem bogomolov : LogBound.FixedField.Bogomolov := by
  sorry

end SectionConjecture.Phase2
