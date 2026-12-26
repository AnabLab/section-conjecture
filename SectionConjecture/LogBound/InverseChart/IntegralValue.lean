import SectionConjecture.LogBound.InverseChart.Regular

/-!
# Coefficients of the regular functions on the inverse chart

Trperiod 779–795. A centred regular coordinate has integral
coefficients after the same input scaling. Its original constant
need only lie in the fixed field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart.Regular.Formula

noncomputable section

open MvPowerSeries

variable {k R σ J : Type} [Field k] [CommRing R] [Algebra k R]
  {q : R →ₐ[k] k} {r : Regular q} {f : R →ₐ[k] MvPowerSeries J k}
  {y : MvPowerSeries J k}

theorem constant (hf : ∀ a, constantCoeff (f a) = q a) (hy : f r.den * y = f r.num) :
    constantCoeff y = r.centre := by
  have h := congrArg constantCoeff (r.relation f hy)
  rw [map_add, map_mul, hf, hf, r.rhs_zero, r.defect_zero, zero_mul, add_zero, map_sub,
    constantCoeff_C, sub_eq_zero] at h
  exact h

variable [Fintype σ] [CharZero k] {u : σ → R} (w : Formula r u) {s : Set k}
  (G : Complexity.Ground s) {F : IntermediateField ℚ k} {m : ℕ}

/-- The integrality assertion is for the difference, in all degrees. -/
theorem integral (hF : G.field ≤ F) (hm : 0 < m) (hd : G.den ∣ m) (hw : w.data ⊆ s)
    (hf : ∀ a, constantCoeff (f a) = q a)
    (hx : ∀ i d, coeff d ((m : k)⁻¹ • f (shift q u i)) ∈ integers F)
    (hy : f r.den * y = f r.num) (d : J →₀ ℕ) :
    coeff d (y - C r.centre) ∈ integers F := by
  have hu := w.upper.integral G hF hm hd (fun _ hx => hw (Or.inr (Or.inl hx))) f hx
  have hl := w.lower.integral G hF hm hd (fun _ hx => hw (Or.inr (Or.inr hx))) f hx
  have hl₀ : constantCoeff (f r.defect) = 0 := (hf _).trans r.defect_zero
  have hz : constantCoeff (y - C r.centre) = 0 := by
    rw [map_sub, constantCoeff_C, constant hf hy, sub_self]
  have H (n : ℕ) : y - C r.centre ∈ segment (integers F) n := by
    induction n with
    | zero => exact segment_zero hz
    | succ n ih =>
      rw [r.relation f hy]
      have hi := segment_step ((segment (integers F) n).one_mem) (hl n) ih hl₀ hz
      rw [one_mul] at hi
      exact (segment (integers F) (n+1)).add_mem (hu _) hi
  exact mem_segment_iff.mp (H d.degree) d le_rfl

/-- The fixed field contains all coefficients, including the constant. -/
theorem coefficients (hF : G.field ≤ F) (hm : 0 < m) (hd : G.den ∣ m) (hw : w.data ⊆ s)
    (hf : ∀ a, constantCoeff (f a) = q a)
    (hx : ∀ i d, coeff d ((m : k)⁻¹ • f (shift q u i)) ∈ integers F)
    (hy : f r.den * y = f r.num) (d : J →₀ ℕ) :
    coeff d y ∈ F ∧ (d ≠ 0 → IsIntegral ℤ (coeff d y)) := by
  by_cases h : d = 0
  · rw [h, coeff_zero_eq_constantCoeff, constant hf hy]
    exact ⟨hF (G.contains (hw w.centre_mem)), fun he => (he rfl).elim⟩
  have hi := w.integral G hF hm hd hw hf hx hy d
  rw [map_sub, coeff_C_of_ne_zero h, sub_zero, mem_integers] at hi
  exact ⟨hi.1, fun _ => hi.2⟩

end
end SectionConjecture.LogBound.InverseChart.Regular.Formula
