import SectionConjecture.LogBound.CorrectionSlots.OmitPoints
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagNormBounds

/-!
# The two ramp estimates on the actual physical code

Separate the stationary and shutter-dependent terms before charging the
point coordinates. A shutter-dependent exponent sees no point slot.
Small values, in particular time and the inverse denominator, need no
positive budget in a bound for the absolute value of a monomial.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Polylogarithm PolyAction
open RegisterMatch MvPolynomial Coding.OutputJets Scales
open scoped Classical

/-- A separate logarithmic upper bound for each slot away from the ramp. -/
/-- The charge of the other slots per unit of ramp degree. -/
def rampCharge {Q : Type} [Fintype Q] [DecidableEq Q] (u : Q) (r e : Q → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase u, r j * e j

private theorem mono_ramp {Q : Type} [Fintype Q] [DecidableEq Q]
    (u : Q) (r e : Q → ℝ) (y : Q → ℂ) (m : Q →₀ ℕ) (a : ℝ)
    (he : 0 ≤ e) (rate : ∀ j, (m j : ℝ) ≤ m u * r j)
    (hy : ∀ j ≠ u, m j ≠ 0 → ‖y j‖ ≤ Real.exp (e j))
    (hu : ‖y u‖ ≤ Real.exp (-(a + rampCharge u r e))) :
    ‖monoEval m y‖ ≤ Real.exp (-(a * m u)) := by
  have hs : ∏ j ∈ Finset.univ.erase u, ‖y j ^ m j‖ ≤ Real.exp (m u * rampCharge u r e) := by
    rw [rampCharge, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
    rw [norm_pow, ← mul_assoc]
    refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (rate j) (he j)))
    rw [Real.exp_nat_mul]
    by_cases hm : m j = 0
    · simp [hm]
    · exact pow_le_pow_left₀ (norm_nonneg _) (hy j (Finset.ne_of_mem_erase hj) hm) _
  rw [monoEval_prod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u), norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _) hs
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

variable {V : FI} {z : Parameters} {I : Type} [Fintype I] [DecidableEq I]
  {T : PhysicalTape V z I} {B : Band} {k : ℝ} {r r₁ r₂ : output V → ℝ}

namespace Bounds

/-- Bound the total degree of a corrected monomial from the rate cap. -/
theorem playback_degree (H : T.Bounds B k r r₁ r₂) (step : Bool)
    {M : ℝ} (hM : 0 ≤ M) (rates : ∀ j, T.rates (combined r r₁ r₂ step) j ≤ M)
    {m : z.model.Q →₀ ℕ} (hm : m ∈ (z.layout I).shape.support (T.corrected.step step)) :
    (m.degree : ℝ) ≤ Fintype.card z.model.Q * ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * M) := by
  obtain ⟨_, hcap, hrate⟩ := H.corrected.step step hm
  refine degree_le_card_mul fun j => (hrate j).trans ?_
  exact (mul_le_mul_of_nonneg_left (rates j) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap) hM)

set_option maxHeartbeats 400000 in
/-- Use the appropriate ramp budget according to whether the shutter occurs. -/
theorem playback_decay (H : T.Bounds B k r r₁ r₂) (step : Bool)
    (y : z.model.Q → ℂ) (a : ℝ) (e f : z.model.Q → ℝ) (he : 0 ≤ e) (hf : 0 ≤ f)
    (fixedSlots : ∀ j ≠ T.rampIndex, ‖y j‖ ≤ Real.exp (e j))
    (shutterSlots : ∀ j ≠ T.rampIndex, (∀ i, j ≠ T.pointIndex i) → ‖y j‖ ≤ Real.exp (f j))
    (fixedRamp : ‖y T.rampIndex‖ ≤ Real.exp (-(a + rampCharge T.rampIndex (T.rates r) e)))
    (shutterRamp : ‖y T.rampIndex‖ ≤ Real.exp (-(a +
      rampCharge T.rampIndex (T.rates (combined r r₁ r₂ step)) f)))
    {m : z.model.Q →₀ ℕ} (hm : m ∈ (z.layout I).shape.support (T.corrected.step step)) :
    0 < m T.rampIndex ∧ ‖monoEval m y‖ ≤ Real.exp (-(a * m T.rampIndex)) := by
  by_cases fixed : m T.i = 0
  · obtain ⟨pos, _, rates⟩ := H.corrected.fixed step fixed hm
    exact ⟨pos, mono_ramp T.rampIndex _ e y m a he rates (fun j hj _ => fixedSlots j hj) fixedRamp⟩
  · let u : (z.layout I).shape.active (T.corrected.step step) T.i :=
      ⟨m, by rw [Shape.mem_active]; exact ⟨hm, fixed⟩⟩
    obtain ⟨pos, _, rates⟩ := T.correction_degree H step u
    refine ⟨pos, mono_ramp T.rampIndex _ f y m a hf rates ?_ shutterRamp⟩
    intro j hj hmj
    apply shutterSlots j hj
    rintro i rfl
    exact hmj (T.omit_points step u i)

end Bounds
end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
