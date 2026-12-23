import SectionConjecture.LogBound.WireBound.Wire

/-!
# An integrable upper bound from the two branch prices

[S], Proposition `prop:cloud-templates`, and equation (21.4).
For membership in the origin component we retain the two different
branch prices in the width inequality. A common maximum would lose
the decay as the strike increases.
-/

open Matrix

namespace SectionConjecture.LogBound.WireBound

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Tensor.Flat Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter WireTensor

variable [HasFullValueGroup]

omit [HasFullValueGroup] in
/-- After subtracting the baseline, only the exponential of the
difference of the two scores remains in the upper bound. -/
theorem price_le {x A B u : ℝ} (hu : 0 < u) (hx : 0 < x)
    (h : x ^ u⁻¹ ≤ Real.exp B ^ u⁻¹ + Real.exp A ^ u⁻¹) :
    Real.log x - A ≤ u * Real.exp ((B - A) / u) := by
  rw [← Real.exp_mul, ← Real.exp_mul, ← div_eq_mul_inv, ← div_eq_mul_inv] at h
  have e : Real.exp (B / u) = Real.exp (A / u) * Real.exp ((B - A) / u) := by
    rw [← Real.exp_add, ← add_div, add_sub_cancel]
  rw [e, ← mul_add_one] at h
  have k := h.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.log_le_iff_le_exp (by positivity), Real.log_rpow hx,
    inv_mul_eq_div] at k
  rw [← div_le_iff₀' hu, sub_div]
  linarith

/-- The finite-place sum law, retaining each branch separately. -/
theorem switch {X : Type} [Finite X] [Nonempty X] {b : ValuedVolumeData}
    {L : Layout Plane X} {D : Finset Plane} (hd : D.Nonempty) (hl : L.supp ⊆ D)
    {A B u : ℝ} (hu : 0 < u) (hw : width D ≤ u) {x y : X → ℂ} (hne : x + y ≠ 0)
    (hx : b.price.ρ L x ≤ Real.exp B) (hy : b.price.ρ L y ≤ Real.exp A) :
    b.price.log L (x + y) - A ≤ u * Real.exp ((B - A) / u) := by
  have h := b.price.sum hd hl hu hw (fun i : Bool => if i then x else y)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h
  exact price_le hu (b.price.pos L hne) (h.trans (add_le_add
    (Real.rpow_le_rpow (b.price.nonneg ..) hx (by positivity))
    (Real.rpow_le_rpow (b.price.nonneg ..) hy (by positivity))))

end
end SectionConjecture.LogBound.WireBound
