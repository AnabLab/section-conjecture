import SectionConjecture.LogBound.SeedEstimates.CirclePattern

/-!
# Transporting the specified integral arrows

Trmark 298–318 and basischange 70–105. Transport a fixed numerator
with the integral changes at the two vertices. This retains its
denominator, and gives the commutative square on the actual band.
At a sum vertex, use the block sum in the same order as the two inputs.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Wire

variable [M : World] [Arith M] [BandRules M] {i j : Type}
    [Fintype i] [DecidableEq i] [FrameIx i] [Fintype j] [DecidableEq j] [FrameIx j]

/-- Use the issued integer arrow, transported on both sides. No choice of
a new denominator at the observation is needed. -/
theorem transport_numer (K : Band) (S : GL i (★ℤ_[2])) (T : GL j (★ℤ_[2]))
    {r r' : Matrix j i (★ℚ_[2])} {F : Matrix j i (★ℤ_[2])} (h : Numer r F)
    (sq : T.val.map dyMap * r = r' * S.val.map dyMap) :
    ∃ F', Numer r' F' ∧
      (K.pMap T.val).comp (K.pMap F) = (K.pMap F').comp (K.pMap S.val) := by
  refine ⟨T.val * F * S⁻¹.val, ?_, ?_⟩
  · obtain ⟨n, hn, e⟩ := h
    refine ⟨n, hn, ?_⟩
    rw [Matrix.map_mul, Matrix.map_mul, e, Matrix.mul_smul, sq, Matrix.smul_mul,
      Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mul_one]
  · rw [← Band.pMap_mul, ← Band.pMap_mul, Matrix.mul_assoc _ S⁻¹.val,
      Units.inv_mul, Matrix.mul_one]

/-- The output change for the two children commutes with the band merge. -/
theorem merge_frames (K : Band) (S : GL i (★ℤ_[2])) (T : GL j (★ℤ_[2])) :
    (K.pMap (glSum (S, T)).val).comp (K.merge (ixOf i) (ixOf j)) =
      (K.merge (ixOf i) (ixOf j)).comp ((K.pMap S.val).prodMap (K.pMap T.val)) := by
  have left : (K.pMap (glSum (S, T)).val).comp (K.inl (ixOf i) (ixOf j)) =
      (K.inl (ixOf i) (ixOf j)).comp (K.pMap S.val) := by
    rw [Band.pMap_inl, ← K.pMap_matInl i j, ← Band.pMap_mul, glSum_val,
      matInl, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    apply congrArg (fun F => K.pMap F)
    ext u v
    cases u <;> rfl
  have right : (K.pMap (glSum (S, T)).val).comp (K.inr (ixOf i) (ixOf j)) =
      (K.inr (ixOf i) (ixOf j)).comp (K.pMap T.val) := by
    rw [Band.pMap_inr, ← K.pMap_matInr i j, ← Band.pMap_mul, glSum_val,
      matInr, Matrix.fromRows_mul, Matrix.zero_mul, Matrix.one_mul]
    apply congrArg (fun F => K.pMap F)
    ext u v
    cases u <;> rfl
  ext z
  obtain ⟨x, y, rfl⟩ := Wire.surjective_pair z
  simp only [Band.merge, Hom.comp_apply, Hom.coprod_pair, Hom.prodMap_pair, Hom.map_add]
  simpa only [Hom.comp_apply] using
    congrArg₂ (· + ·) (congrArg (fun f => f x) left) (congrArg (fun f => f y) right)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
