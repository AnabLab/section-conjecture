import SectionConjecture.LogBound.JointPlan.Centres.Simultaneous

/-!
# Transporting a simultaneous basis

A change of output coordinates which preserves the raw kernel and
preliminary restrictions in both directions can be applied before
constructing the simultaneous basis. Pulling the basis back costs one
matrix multiplication in each direction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Equations.Jet Matrix

section

variable {J : Type} [Fintype J] [DecidableEq J] {M T : Matrix J J ℂ}

theorem transport_entry_mul_le {B C : ℝ}
    (hT : ∀ i j, ‖T i j‖ ≤ C) (hM : ∀ i j, ‖M i j‖ ≤ B) (i j : J) :
    ‖(T * M) i j‖ ≤ Fintype.card J * (C * B) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : J, C * B := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (hT i k) (hM k j) (norm_nonneg _) ((norm_nonneg _).trans (hT i k))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem pull_adapted {V : Set (J → ℂ)} (hT : IsUnit T)
    (stable : ∀ x, x ∈ V ↔ T *ᵥ x ∈ V) (a : Adapted M V) : Adapted (T⁻¹ * M) V := by
  obtain ⟨I, hI⟩ := a
  refine ⟨I, fun x => ?_⟩
  rw [stable, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (T.isUnit_iff_isUnit_det.mp hT)]
  exact hI x

private theorem pull_tape {F G : Tape ℂ J} (hT : IsUnit T)
    (step : ∀ k x, x ∈ F k ↔ T *ᵥ x ∈ G k) : push T⁻¹ G = F := by
  have ht := T.isUnit_iff_isUnit_det.mp hT
  funext k
  ext x
  change (∃ y, y ∈ G k ∧ T⁻¹ *ᵥ y = x) ↔ x ∈ F k
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [step, mulVec_mulVec, mul_nonsing_inv _ ht, one_mulVec]
  · intro hx
    refine ⟨_, (step k x).mp hx, ?_⟩
    rw [mulVec_mulVec, nonsing_inv_mul _ ht, one_mulVec]

end

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI} {a : Central S K h d}
    {e : Presentation a L R} {arc : Bool} {F G : Tape ℂ (ListIndex S)} {B C : ℝ}

/-- Pull back the basis and its adapted subsets by the same matrix. -/
theorem Simultaneous.transport (base : Simultaneous e arc G B)
    (T : Matrix (ListIndex S) (ListIndex S) ℂ) (hT : IsUnit T)
    (bounds : ∀ i j, ‖T i j‖ ≤ C ∧ ‖T⁻¹ i j‖ ≤ C)
    (step : ∀ k x, x ∈ F k ↔ T *ᵥ x ∈ G k)
    (ker : ∀ x, x ∈ Set.range (fun z => e.vector z 0 0 0 0 0 0 0) ↔
      T *ᵥ x ∈ Set.range (fun z => e.vector z 0 0 0 0 0 0 0))
    (pre : ∀ mode i c x n v, v ∈ e.preliminary mode i c x n ↔
      T *ᵥ v ∈ e.preliminary mode i c x n) :
    Simultaneous e arc F (Fintype.card (ListIndex S) * (C * B)) := by
  obtain ⟨d, M, hm, hb, hk, hp⟩ := base
  refine ⟨d, T⁻¹ * M, ⟨(isUnit_nonsing_inv_iff.mpr hT).mul hm.unit, ?_⟩, ?_,
    pull_adapted hT ker hk, fun h m i c x n => pull_adapted hT (pre m i c x n) (hp h m i c x n)⟩
  · rw [push_mul, hm.eq, pull_tape hT step]
  · intro i j
    refine ⟨transport_entry_mul_le (fun l k => (bounds l k).2) (fun l k => (hb l k).1) i j, ?_⟩
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (T.isUnit_iff_isUnit_det.mp hT),
      mul_comm C B]
    exact transport_entry_mul_le (fun l k => (hb l k).2) (fun l k => (bounds l k).1) i j

end SectionConjecture.LogBound.JointPlan.Centres
