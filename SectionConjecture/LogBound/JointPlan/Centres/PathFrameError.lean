import SectionConjecture.LogBound.JointPlan.Centres.MovingPathFrames

/-!
# Keep the same path change on the two nearby moving frames

Only the finite set of integral origins enters the constant. Both
matrices are multiplied on the left in the same table coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows
open FlagInterpolation MarkedWires Matrix PeriodFlags

variable {W : FI} {h d R : ℕ} {band : CentralBand} (a : WireSide W h d R band)

theorem pathFrame_diff (z : Fin h → ℤ) {M N : BlockFrame W.α} {δ : ℝ}
    (hd : ∀ i j, ‖N.mat i j - M.mat i j‖ ≤ δ) (i j : W.α) :
    ‖(a.pathFrame z N).mat i j - (a.pathFrame z M).mat i j‖ ≤ a.pathCost z * δ := by
  let S := (a.basis.pathGL (translateGL d z)).val
  let B := max (entrySum S) (entrySum S⁻¹)
  have hs (l k) : ‖S l k‖ ≤ B := (norm_le_entrySum S l k).trans (le_max_left ..)
  have hδ := (norm_nonneg _).trans (hd i j)
  have hb : Fintype.card W.α * (B * δ) ≤ a.pathCost z * δ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  change ‖(S * N.mat) i j - (S * M.mat) i j‖ ≤ _
  rw [← Matrix.sub_apply, ← Matrix.mul_sub]
  exact (transport_entry_mul_le hs (M := N.mat - M.mat) hd i j).trans hb

theorem finite_pathFrame_error {offsets : Set (Fin h → ℤ)} (fin : offsets.Finite) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ offsets, ∀ {M N : BlockFrame W.α} {K δ : ℝ},
      M.Bounded K → (∀ i j, ‖N.mat i j - M.mat i j‖ ≤ δ) →
      (a.pathFrame z M).Bounded (C * K) ∧
      ∀ i j, ‖(a.pathFrame z N).mat i j - (a.pathFrame z M).mat i j‖ ≤ C * δ := by
  obtain ⟨C, hC⟩ := (fin.image a.pathCost).bddAbove
  refine ⟨max 1 C, le_max_left .., ?_⟩
  intro z hz M N K δ bound diff
  have le : a.pathCost z ≤ max 1 C := (hC (Set.mem_image_of_mem _ hz)).trans (le_max_right ..)
  constructor
  · intro i j
    have up := mul_le_mul_of_nonneg_right le ((norm_nonneg _).trans (bound i j).1)
    exact ⟨(a.pathFrame_bounded z bound i j).1.trans up, (a.pathFrame_bounded z bound i j).2.trans up⟩
  · intro i j
    exact (a.pathFrame_diff z diff i j).trans
      (mul_le_mul_of_nonneg_right le ((norm_nonneg _).trans (diff i j)))

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
