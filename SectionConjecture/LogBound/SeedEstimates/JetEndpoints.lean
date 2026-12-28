import SectionConjecture.LogBound.SeedEstimates.JetOpen

/-!
# The extreme steps of the prescribed jet at every point

For #2720. The range of the frame degrees is fixed at the generic point.
The right inverse of the frame descends to the desk, so the lowest step
remains full after any specialization.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags
open Matrix PeriodFlags

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {T : FlagData K h}
    {t : FrameData T d R} {D : Desk K} (c : JetChart t D)

private theorem frame_right_inverse :
    frameAt c.entry * frameInvAt c.entry = 1 := by
  have hM : (frameAt c.entry).map D.val = t.M.val := by
    ext i j
    simp [frameAt, c.value, FrameData.val]
  have hN : (frameInvAt c.entry).map D.val = (t.M⁻¹).val := by
    ext i j
    simp [frameInvAt, c.value, FrameData.val]
  apply Matrix.map_injective (f := D.val) D.inj
  dsimp only
  rw [Matrix.map_mul, hM, hN, Units.mul_inv, Matrix.map_one _ D.val.map_zero D.val.map_one]

/-- All coordinates survive through step `-R`, including at special points. -/
theorem top {L : Type} [Field L] (φ : D.A →+* L) (k : ℤ) (hk : k ≤ -(R : ℤ)) :
    c.target φ k = ⊤ := by
  have full : t.M.val *ᵥ (fun _ => (1 : K)) ∈ framed t.M.val t.e k := by
    rw [← t.adapted, flag, ite_eq_left hk]
    exact Submodule.mem_top
  have deg := (mem_framed_mulVec t.M).mp full
  rw [target]
  apply top_unique
  intro v _
  refine mem_framed.mpr ⟨(frameInvAt c.entry).map φ *ᵥ v,
    fun i hi => (one_ne_zero (deg i hi)).elim, ?_⟩
  rw [mulVec_mulVec, ← Matrix.map_mul, c.frame_right_inverse,
    Matrix.map_one _ φ.map_zero φ.map_one, one_mulVec]

/-- No frame column survives a strictly positive step. -/
theorem bot {L : Type} [Field L] (φ : D.A →+* L) (k : ℤ) (hk : 0 < k) :
    c.target φ k = ⊥ := by
  have deg : ∀ i, t.e i < k := by
    intro i
    by_contra hi
    have hv : t.M.val *ᵥ Pi.single i (1 : K) ∈ framed t.M.val t.e k := by
      apply (mem_framed_mulVec t.M).mpr
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [hji]
    have hlow : ¬ k ≤ -(R : ℤ) := by omega
    rw [← t.adapted, flag, ite_eq_right hlow, ite_eq_left hk, Submodule.mem_bot] at hv
    have zero := congrArg (fun v => (t.M⁻¹).val *ᵥ v) hv
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at zero
    have hi0 : (1 : K) = 0 := by simpa using congrFun zero i
    exact one_ne_zero hi0
  rw [target]
  apply bot_unique
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_framed.mp hv
  have hzero : x = 0 := funext fun i => hx i (deg i)
  rw [Submodule.mem_bot, hzero, mulVec_zero]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
