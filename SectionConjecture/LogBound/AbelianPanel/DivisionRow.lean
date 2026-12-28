import SectionConjecture.LogBound.PeriodFlags.FinitePathPoints

/-!
# A normalized row of classes

An injective pullback at a complex endpoint suffices to identify the
multiples of the first column before base change. A linear functional
reading the normalized row pulls back along the same map.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.AbelianPanel

variable {R ι M M' : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M']

/-- The first column generates every column, with a linear reading of their coefficients. -/
structure NormalizedRow (o : ι) (z : ι → R) (x : ι → M) : Prop where
  column : ∀ i, x i = z i • x o
  reading : ∃ f : M →ₗ[R] R, ∀ i, f (x i) = z i

namespace NormalizedRow

variable {o : ι} {z : ι → R} {x : ι → M}

/-- A boundary with reading one supplies the required normalization. -/
theorem of_boundary (one : z o = 1) (b : M) (col : ∀ i, x i = z i • b)
    (f : M →ₗ[R] R) (hb : f b = 1) : NormalizedRow o z x where
  column i := by rw [col i, col o, one, one_smul]
  reading := ⟨f, fun i => by rw [col, map_smul, hb, smul_eq_mul, mul_one]⟩

/-- Detect a normalized row after an injective linear map. -/
theorem of_injective (g : M →ₗ[R] M') (hg : Function.Injective g) {y : ι → M'}
    (hy : ∀ i, g (x i) = y i) (row : NormalizedRow o z y) : NormalizedRow o z x := by
  obtain ⟨f, hf⟩ := row.reading
  refine ⟨fun i => hg ?_, f.comp g, fun i => ?_⟩
  · rw [map_smul, hy, hy, row.column i]
  · rw [LinearMap.comp_apply, hy, hf]

end NormalizedRow
end SectionConjecture.LogBound.AbelianPanel
