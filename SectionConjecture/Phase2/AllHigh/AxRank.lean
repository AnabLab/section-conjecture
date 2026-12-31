import SectionConjecture.Phase2.AllHigh.LinearAlgebra

/-! # The tangent rank inequality from the defect bound -/

set_option autoImplicit false

open Module

namespace SectionConjecture.Phase2.AllHigh

/-- The dimension inequality from Ax's theorem implies the strict tangent-rank bound in
§3, `eq:ax-tangent-before-degeneration`, by rank-nullity and injectivity of `L`. -/
theorem ax_rank_lt_intersection {V W E : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup E] [Module ℂ E] (L : V →ₗ[ℂ] W) (hL : Function.Injective L)
    (g : W →ₗ[ℂ] E) (D : Submodule ℂ V) (T : Submodule ℂ W) (hDT : D.map L ≤ T)
    (n : ℕ) (hn : n ≤ finrank ℂ D)
    (hAx : finrank ℂ V < n + finrank ℂ (LinearMap.ker (g.comp L))) :
    finrank ℂ ((LinearMap.range L).map g) < finrank ℂ (LinearMap.range L ⊓ T : Submodule ℂ W) := by
  have hDle : D.map L ≤ LinearMap.range L ⊓ T := le_inf LinearMap.map_le_range hDT
  have hdim := (Submodule.equivMapOfInjective L hL D).finrank_eq
  have hbound := Submodule.finrank_mono hDle
  have hrank := (g.comp L).finrank_range_add_finrank_ker
  rw [← LinearMap.range_comp]
  omega

end SectionConjecture.Phase2.AllHigh
