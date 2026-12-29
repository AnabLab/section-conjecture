import SectionConjecture.LogBound.ScalarSteps.CalendarPlays

/-!
# Measured flags under a small error in the whole matrix

Trwindow 349–352 and trcal 449–475. The Taylor estimate is entrywise
on the active columns. Control of the inverse at polynomial cost suffices
to transfer the weighted bounds from the physical calculation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.ScalarSteps

open OAI.Analysis OAI.NumberTheory.Transcendence
open Schanuel Growth MovingFlags PeriodBounds Filter Matrix
open PadicSchanuel Polylogarithm FourierFrames

variable {ι I : Type} {u : Ultrafilter ι} {K S : LogScale u}
  [Fintype I] [DecidableEq I]

private theorem weighted_error (d : WeightScale K) (w : I → ℕ)
    {g h : GL I (UltraGerm u ℂ)}
    (small : K.log.All .tiny (g.val - h.val))
    (old : K.log.All .sub (d.dress w g).val) :
    K.log.All .sub (d.dress w h).val := by
  have t : K.log.All .tiny ((d.dress w g).val - (d.dress w h).val) := by
    have e := ((d.mild_D w).rev.mul_tiny small).tiny_mul (d.mild_D w).val
    rw [Matrix.mul_sub, Matrix.sub_mul] at e
    exact e
  intro i j
  simpa only [Matrix.sub_apply, sub_sub_cancel] using (old i j).sub (t.toLow.toSub i j)

/-- To control the scaled change of frame it suffices to have a polynomial
bound on the unscaled inverse and a negligible error in the forward matrix. -/
theorem weighted_guard_of_close (hs : IntermediateScale K S) (d : WeightScale K)
    (w : I → ℕ) {g h : GL I (UltraGerm u ℂ)} (hg : K.log.Guard .sub (d.dress w g))
    (inverse : K.log.All .mild h⁻¹.val) (close : K.All .tiny (g.val - h.val)) :
    K.log.Guard .sub (d.dress w h) := by
  have gap (c : ℝ) : ∀ᶠ i in u, c * K.log.height i ≤ K.height i := by
    filter_upwards [hs.lower c, hs.upper 1] with i hl hu
    exact hl.trans (by simpa only [one_mul] using hu)
  have fwd : K.log.All .tiny (g.val - h.val) := fun i j => (close i j).toLow.stepDn gap
  have rev : K.log.All .tiny (g⁻¹.val - h⁻¹.val) := by
    have t := (inverse.mul_tiny fwd).tiny_mul (d.mild_of_dress w hg).rev
    rw [Matrix.mul_sub, Units.inv_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Units.mul_inv, Matrix.mul_one, Matrix.one_mul] at t
    intro i j
    rw [Matrix.sub_apply, ← neg_sub]
    exact (t i j).neg
  refine ⟨weighted_error d w fwd hg.val, ?_⟩
  rw [← d.dress_inv]
  exact weighted_error d w rev (by rw [d.dress_inv]; exact hg.rev)

section Comparison

variable [StateSpace.Facts] {B : ScaledFamily ι} {K S : LogScale B.U}
    {N R : ℕ} {η : ℝ} (F : Measurement B K S N R η)

/-- Keep the weights and degrees of the physical endpoint when replacing
the complete matrix by the exact model. Only the original matrix needs
the graded bounds used for the disk estimates. -/
theorem measured_matrix_of_close (w k : I → ℕ) {x y : ι → GL I ℂ}
    (tx : (coincidentProfile w k (linearGerm B.U x)).ScaledTame K.dial S N)
    (hk : ∀ i, 0 < K.height i) {H : ι → ℝ}
    (grow : Tendsto (fun i => H i / K.height i) B.U atTop)
    (close : ∀ᶠ i in B.U, ∀ a b, dist ((x i).val a b) ((y i).val a b) ≤ Real.exp (-H i))
    {P : ℕ} (bound : ∀ᶠ i in B.U, ∀ a b, ‖(y i)⁻¹.val a b‖ ≤ K.height i ^ P) :
    F.x (coincidentProfile w k (linearGerm B.U x)) =
      F.x (coincidentProfile w k (linearGerm B.U y)) := by
  have err : K.All .tiny ((linearGerm B.U x).val - (linearGerm B.U y).val) := by
    intro a b
    apply (K.tiny_seqGerm (fun i => (x i).val a b - (y i).val a b)).mpr
    intro c _
    filter_upwards [close, grow.eventually (eventually_ge_atTop c)] with i hi hc
    rw [← dist_eq_norm_sub]
    refine (hi a b).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_mul, neg_le_neg_iff]
    exact (le_div_iff₀ (hk i)).mp hc
  have inv : K.log.All .mild (linearGerm B.U y)⁻¹.val := by
    rw [← linearGerm_inv]
    intro a b
    refine ⟨(P : ℝ) + 1, by positivity, ?_⟩
    apply (K.bound_log (fun i => (y i)⁻¹.val a b) _).mpr
    filter_upwards [bound, K.grows.eventually (eventually_ge_atTop 1)] with i hi h
    rw [← Nat.cast_succ, Real.rpow_natCast]
    exact (hi a b).trans (pow_le_pow_right₀ h (Nat.le_succ P))
  have ty := coincidentProfile_tame (w := w) (k := k) F.midscale tx.wt_le tx.act_le
    (weighted_guard_of_close F.midscale K.dial w tx.dorm inv err)
  let m := fun _ : ι => (1 : Matrix I I ℤ)
  have arrow := coincidentProfile_arrow (k := k) (M := matrixGerm B.U m)
    (g := linearGerm B.U x) (h := linearGerm B.U y) F.midscale tx.dorm ty.dorm
    (by rw [show matrixGerm B.U m = 1 from matrixGerm_one _,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]; exact err)
  have move := F.arrowDial (M := m) tx ty arrow
  have eq (i : ι) : ⇑(ComplexDigits.iAct (screen K R i) (m i)ᵀ) = id := by
    funext a
    simp only [m, Matrix.transpose_one, ComplexDigits.iAct_one, id_eq]
  simp only [eq] at move
  have len : (F.x (coincidentProfile w k (linearGerm B.U y))).length =
      (F.x (coincidentProfile w k (linearGerm B.U x))).length := by
    rw [F.lengthDial ty, F.lengthDial tx]
    rfl
  have h := LimitState.relabel_eq_of_length
    (Scale.QuasiAdditiveEquiv.refl (X := fun i => ComplexDigits (screen K R i) I))
    move len.le
  exact h.symm.trans (LimitState.relabel_refl _)

end Comparison

end SectionConjecture.LogBound.ScalarSteps
