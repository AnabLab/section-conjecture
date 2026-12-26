import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.RadialEstimate
import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.GridTests

/-!
# Uniform loss in the vertical disk argument

Proof-SeedSquare §4. Bound the deficit by two errors, one for the
Poisson comparison and one for the error at the centre. The latter
uses the actual depth and the common bound on the number of poles.
All the estimates precede the choice of phases and replica.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Filter HodgeBounds
open AnnularComparison Transport Transport.Exterior
open scoped Grid Topology

/-- Loss incurred in taking the square of the trace estimate. -/
theorem refund {I y r a A : ℝ} (hI : 0 ≤ I) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hA : a ≤ A) (h : √2 * a ≤ √(I * y) + r) :
    2 * a ^ 2 ≤ y + (2 * A ^ 2 * |I - 1| + 2 * √2 * A * r) := by
  have hA' := ha.trans hA
  by_cases small : 2 * a ^ 2 ≤ y
  · exact small.trans (le_add_of_nonneg_right (by positivity))
  have t : 2 * a ^ 2 ≤ I * y + 2 * √2 * a * r := by
    have hs : (√2 * a) ^ 2 = 2 * a ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    by_cases near : r ≤ √2 * a
    · have hsq := pow_le_pow_left₀ (sub_nonneg.mpr near) (sub_le_iff_le_add.mpr h) 2
      rw [Real.sq_sqrt (mul_nonneg hI hy)] at hsq
      nlinarith only [hs, hsq, sq_nonneg r]
    · nlinarith only [hs, mul_nonneg hI hy,
        mul_le_mul_of_nonneg_left (le_of_not_ge near) (by positivity : 0 ≤ √2 * a), sq_nonneg a]
  have h₁ : I * y ≤ y + 2 * A ^ 2 * |I - 1| := by
    rw [← sub_le_iff_le_add', ← sub_one_mul, mul_comm (I - 1)]
    refine (mul_le_mul_of_nonneg_left (le_abs_self (I - 1)) hy).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_of_not_ge small).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hA 2) zero_le_two))
      (abs_nonneg _)
  have h₂ : 2 * √2 * a * r ≤ 2 * √2 * A * r := by gcongr
  linarith only [t, h₁, h₂]

/-- The two terms in the comparison are small together. The bound
on the depth divided by the scale is included in C. -/
def allowance (d P D : ℕ) (A J' C k η S : ℝ) : ℝ :=
  2 * A ^ 2 * |((1 - Real.exp (-S)) ^ 2)⁻¹ - 1| +
  2 * √2 * A * (J' * idealFrac d P k + 8 * (D + 1 : ℝ) * η * C)

/-- The scale can grow at any rate compatible with the depth.
The mode fraction tends to zero independently. -/
theorem allowance_tendsto {α : Type*} {l : Filter α} {k η S : α → ℝ}
    (hk : Tendsto k l atTop) (hη : Tendsto η l (𝓝 0)) (hs : Tendsto S l atTop)
    (d P D : ℕ) (A J' C : ℝ) :
    Tendsto (fun i => allowance d P D A J' C (k i) (η i) (S i)) l (𝓝 0) := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)
  have hi := (((tendsto_const_nhds (x := (1:ℝ))).sub ht).pow 2).inv₀ (by norm_num)
  have hf := (tendsto_idealFrac d P).comp hk
  have hu := (hf.const_mul J').add ((hη.const_mul (8 * (D + 1 : ℝ))).mul_const C)
  have hv := ((hi.sub_const 1).abs.const_mul (2 * A ^ 2)).add (hu.const_mul (2 * √2 * A))
  simpa only [allowance, Function.comp_apply, sub_zero, one_pow, inv_one, sub_self,
    abs_zero, mul_zero, zero_mul, add_zero] using hv

variable {L : Transport.TensorBand} {k η J T δ A : ℝ} {w : L.Signal}

/-- The disk at each retained angle can vary. Its centre norm and
logarithmic loss are the only analytic data used in the budget. -/
theorem sight_of_slices {d P D : ℕ} {S C : ℝ}
    (hk : 0 < k) (hη : 0 ≤ η) (hj : 0 ≤ J + T)
    (hA : Adapter.volume L J T k ≤ A) (hd : L.rank ≤ d)
    (small : allowance d P D A (J+T) C k η S ≤ δ)
    (slices : ∀ x, ∃ B : BlaschkeData, ‖B.cp‖ = Real.exp (-S) ∧ B.dark ≤ C * k ∧
      Nonempty (Transport.TensorBand.SliceFrame w B x D P)) :
    Adapter.Sight L (k := k) η J T w δ := by
  intro x
  obtain ⟨B, norm, dark, h⟩ := slices x
  refine ⟨B, D, P, h, fun y hy htrace => ?_⟩
  have ha : 0 ≤ Adapter.volume L J T k := Real.sqrt_nonneg _
  have hn := ha.trans hA
  have h₁ := B.dark_nonneg
  have hl : 0 ≤ L.tintLoss B D P k η (J+T) :=
    add_nonneg (mul_nonneg hj (idealFrac_nonneg ..)) (by positivity)
  have e := refund (by unfold inflation; positivity) hy hl ha hA htrace
  refine e.trans (add_le_add_right ?_ _)
  refine le_trans ?_ small
  unfold inflation
  rw [norm]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Transport.TensorBand.tintLoss
  apply add_le_add (mul_le_mul_of_nonneg_left (idealFrac_mono hd le_rfl k) hj)
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hk, mul_assoc _ C k]
  exact mul_le_mul_of_nonneg_left dark (by positivity)

/-- Consume the vertical slices furnished by the Hodge comparison
when the depth of the second variable grows at most linearly. -/
theorem sight_of_uniform {d d' N c : ℕ} {S : Bool → ℝ} {C : ℝ}
    (hk : 0 < k) (hη : 0 ≤ η) (hj : 0 ≤ J + T)
    (hA : Adapter.volume L J T k ≤ A) (hd : L.rank ≤ d)
    (depth : S false ≤ C * k)
    (small : allowance d (Transit.glass L d') (6*c) A (J+T) ((N+1:ℝ) * (2*C))
      k η (S false) ≤ δ)
    (slices : Transit.UniformSlices N c d' S w) :
    Adapter.Sight L (k := k) η J T w δ := by
  refine sight_of_slices hk hη hj hA hd small fun x => ?_
  obtain ⟨B, norm, dark, h⟩ := slices x
  refine ⟨B, norm, dark.trans ?_, h⟩
  rw [mul_assoc _ (2*C), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [depth]) (by positivity)

end
end SectionConjecture.LogBound.SeedEstimates
