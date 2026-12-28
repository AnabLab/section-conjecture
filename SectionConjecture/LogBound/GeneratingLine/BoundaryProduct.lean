import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair

/-! The horizontal factors of the paired boundary chart. -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink.Transport

variable {E F : IntermediateField ℚ ℂ} {ι : Type}

/-- The equations of both principal opens over the larger field,
before multiplying by the two extra vertical factors. -/
def boundaryProduct (B : BoundaryPair E ι) (h : E ≤ F) :
    MvPolynomial (Option ι ⊕ Option ι) F :=
  let g := MvPolynomial.map (IntermediateField.inclusion h).toRingHom B.poly
  MvPolynomial.rename Sum.inl g * MvPolynomial.rename Sum.inr g

/-- Evaluation reads the two factors on their original coordinates. -/
theorem boundaryProduct_eval (B : BoundaryPair E ι) (h : E ≤ F)
    (y : Option ι ⊕ Option ι → ℂ) :
    MvPolynomial.aeval y (boundaryProduct B h) = B.eval (y ∘ Sum.inl) * B.eval (y ∘ Sum.inr) := by
  simp only [boundaryProduct, map_mul, MvPolynomial.aeval_def, MvPolynomial.eval₂_rename,
    MvPolynomial.eval₂_map]
  rfl

/-- The paired open also requires both vertical coordinates to be nonzero. -/
theorem boundaryProduct_open (B : BoundaryPair E ι) (h : E ≤ F)
    (y : Option ι ⊕ Option ι → ℂ) :
    (MvPolynomial.aeval y (boundaryProduct B h) ≠ 0 ∧
      y (.inl none) ≠ 0 ∧ y (.inr none) ≠ 0) ↔
      y ∘ Sum.inl ∈ B.open.good ∧ y ∘ Sum.inr ∈ B.open.good := by
  rw [boundaryProduct_eval, mul_ne_zero_iff, B.good_open, B.good_open]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩,
    fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

/-- On the two faces only the product of the chart equations is tested. -/
theorem boundaryProduct_face (B : BoundaryPair E ι) (h : E ≤ F) (u u' : ι → ℂ) :
    MvPolynomial.aeval (Sum.elim (splice u 0) (splice u' 0)) (boundaryProduct B h) ≠ 0 ↔
      u ∈ B.face.good ∧ u' ∈ B.face.good := by
  rw [boundaryProduct_eval, mul_ne_zero_iff, B.good_face, B.good_face]
  rfl

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
