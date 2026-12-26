import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contracting a radial node box with a moving unit

This proves C2.16, point 4 of the finite comparison on the radial probe for issue #2721,
as specified in issue #3406. Rescaling the ray quadratically leaves enough room to
absorb the variation of the unit while preserving both original radius bounds.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open scoped unitInterval

/-- Quadratic rescaling of the ray parameter. -/
private def shrink (r t : I) : I :=
  ⟨(r : ℝ) ^ 2 * t, by
    simpa [pow_two] using unitInterval.mul_mem
      (unitInterval.mul_mem r.prop r.prop) t.prop⟩

/-- The moving unit has no zeros under the stated lower bound. -/
private lemma unit_ne_zero (h : C(I, ℂ)) {K : ℝ} (hk : 0 ≤ K)
    (low : ∀ t, 2 * K < ‖h t‖) (t : I) : h t ≠ 0 := by
  apply norm_pos_iff.mp
  exact lt_of_le_of_lt (by positivity : 0 ≤ 2 * K) (low t)

/-- The correction for the moving unit does not increase the first radius. -/
private lemma factor_bound {d : ℕ} (hd : 0 < d) (h : C(I, ℂ))
    {K : ℝ} (hk : 0 ≤ K) (low : ∀ t, 2 * K < ‖h t‖)
    (lip : ∀ s t : I, ‖h s - h t‖ ≤ K * |(s : ℝ) - (t : ℝ)|) (r t : I) :
    ‖(r : ℂ) ^ d * h (shrink r t) / h t‖ ≤ 1 := by
  have hr0 := r.prop.1
  have hr1 := r.prop.2
  have ht0 := t.prop.1
  have ht1 := t.prop.2
  have hr2 : (r : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  have hst : (shrink r t : ℝ) ≤ t := mul_le_of_le_one_left ht0 hr2
  have hdist : |(shrink r t : ℝ) - t| ≤ 2 * (1 - (r : ℝ)) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    dsimp [shrink]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (sub_nonneg.mpr ht1),
      sq_nonneg (1 - (r : ℝ))]
  have hu : ‖h (shrink r t)‖ ≤ ‖h t‖ + 2 * K * (1 - (r : ℝ)) := by
    have hl := (lip (shrink r t) t).trans (mul_le_mul_of_nonneg_left hdist hk)
    have hn := norm_sub_norm_le (h (shrink r t)) (h t)
    linarith
  have hpow : (r : ℝ) ^ d ≤ r := by
    simpa using pow_le_pow_of_le_one hr0 hr1 hd
  have hprod : (r : ℝ) ^ d * ‖h (shrink r t)‖ ≤ ‖h t‖ := calc
    _ ≤ (r : ℝ) * ‖h (shrink r t)‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ (r : ℝ) * (‖h t‖ + 2 * K * (1 - (r : ℝ))) :=
      mul_le_mul_of_nonneg_left hu hr0
    _ ≤ (r : ℝ) * (‖h t‖ + ‖h t‖ * (1 - (r : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (low t).le
          (sub_nonneg.mpr hr1))) hr0
    _ ≤ ‖h t‖ := by
      nlinarith [mul_nonneg (sq_nonneg (1 - (r : ℝ))) (norm_nonneg (h t))]
  rw [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hr0]
  exact (div_le_one (norm_pos_iff.mpr (unit_ne_zero h hk low t))).mpr hprod

/-- The closed node box over a short ray, with its moving unit retained. -/
def radialUnit (c : ℂ) (d : ℕ) (a b : ℝ) (h : C(I, ℂ)) : Set (ℂ × ℂ × I) :=
  {p | ‖p.1‖ ≤ a ∧ ‖p.2.1‖ ≤ b ∧
    p.1 * p.2.1 = c * (p.2.2 : ℂ) ^ d * h p.2.2}

/-- Quadratic rescaling preserves the node equation and both closed radius bounds. -/
private lemma scale_mem {c : ℂ} {d : ℕ} (hd : 0 < d) {a b : ℝ}
    (h : C(I, ℂ)) {K : ℝ} (hk : 0 ≤ K) (low : ∀ t, 2 * K < ‖h t‖)
    (lip : ∀ s t : I, ‖h s - h t‖ ≤ K * |(s : ℝ) - (t : ℝ)|)
    (r : I) {p : ℂ × ℂ × I} (hp : p ∈ radialUnit c d a b h) :
    ((r : ℂ) ^ d * h (shrink r p.2.2) / h p.2.2 * p.1,
      (r : ℂ) ^ d * p.2.1, shrink r p.2.2) ∈ radialUnit c d a b h := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (factor_bound hd h hk low lip r p.2.2)).trans hp.1
  · rw [norm_mul, norm_pow, Complex.norm_of_nonneg r.prop.1]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ r.prop.1 r.prop.2)).trans hp.2.1
  · change ((r : ℂ) ^ d * h (shrink r p.2.2) / h p.2.2 * p.1) *
      ((r : ℂ) ^ d * p.2.1) = c * (shrink r p.2.2 : ℂ) ^ d * h (shrink r p.2.2)
    have hs : (shrink r p.2.2 : ℂ) = (r : ℂ) ^ 2 * (p.2.2 : ℂ) := by
      simp [shrink]
    calc
      _ = (r : ℂ) ^ d * (r : ℂ) ^ d * (p.1 * p.2.1) *
          h (shrink r p.2.2) / h p.2.2 := by ring
      _ = (r : ℂ) ^ d * (r : ℂ) ^ d *
          (c * (p.2.2 : ℂ) ^ d * h p.2.2) * h (shrink r p.2.2) / h p.2.2 := by
        rw [hp.2.2]
      _ = _ := by
        rw [hs, pow_two, mul_pow, mul_pow]
        field_simp [unit_ne_zero h hk low p.2.2]

/-- A Lipschitz bound small compared with the minimum norm of the unit
suffices for a contraction inside the original closed box. -/
theorem radialUnit_contractible (c : ℂ) {d : ℕ} (hd : 0 < d)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : C(I, ℂ))
    {K : ℝ} (hk : 0 ≤ K) (low : ∀ t, 2 * K < ‖h t‖)
    (lip : ∀ s t : I, ‖h s - h t‖ ≤ K * |(s : ℝ) - (t : ℝ)|) :
    ContractibleSpace (radialUnit c d a b h) := by
  have h0 : ((0 : ℂ), (0 : ℂ), (0 : I)) ∈ radialUnit c d a b h :=
    ⟨by simpa using ha.le, by simpa using hb.le, by simp [zero_pow hd.ne']⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_, h0⟩, ⟨{
    toFun := fun q ↦ ⟨_, scale_mem hd h hk low lip (unitInterval.symm q.1) q.2.prop⟩
    continuous_toFun := by
      dsimp [shrink, unitInterval.symm]
      fun_prop (disch := intro q; exact unit_ne_zero h hk low _)
    map_zero_left := fun p ↦ by
      ext <;> simp [shrink, unit_ne_zero h hk low]
    map_one_left := fun p ↦ by
      ext <;> simp [shrink, zero_pow hd.ne'] }⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Node
