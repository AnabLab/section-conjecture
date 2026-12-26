import SectionConjecture.LogBound.CurveAnchor.HomKernel
import SectionConjecture.LogBound.CurveAnchor.Residue

/-!
# Inertia for the quotient in varying Betti markings

Identify the rational action on the Hom from its dyadic realization.
Over the complex numbers the corrected marking then takes its first
two kernels into the second kernel of the fixed conjugation action.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily Matrix KummerPanel

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Panel 2 (line E).H Ix} (F : Frame V)

abbrev Operator (R : Type) := Matrix PairIx PairIx R

local notation "ι" => algebraMap ℚ ℚ_[2]
local notation "j" => algebraMap ℚ ℂ

/-- Descend the corrected action using the two individual turns. -/
lemma Frame.descend (A B : GL Ix ℚ) (U W : GL Ix ℚ_[2])
    (ha : GeneralLinearGroup.map ι A * U =
      GeneralLinearGroup.map ι F.T⁻¹ * GeneralLinearGroup.map ι A)
    (hb : GeneralLinearGroup.map ι B * W =
      GeneralLinearGroup.map ι F.T⁻¹ * GeneralLinearGroup.map ι B)
    (R : Operator ℚ) (hr : (action U W).val = R.map ι) :
    (action A B).val * R = (action F.T⁻¹ F.T⁻¹).val * (action A B).val := by
  apply Matrix.map_injective (ι).injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, ← hr, map_action, map_action, ← Units.val_mul,
    ← Units.val_mul, ← action_pair, ← action_pair, ha, hb]

private lemma square_kernel (L U R : Operator ℂ) (h : L * R = U * L)
    (v : PairIx → ℂ) {k : ℕ} (hk : k ≤ 2) (hv : (R - 1)^k *ᵥ v = 0) :
    (U - 1)^2 *ᵥ L *ᵥ v = 0 := by
  have eq : (U - 1) * L = L * (R - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h]
  have h2 : (R - 1)^2 *ᵥ v = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
    have h0 : (R - 1)^(n + k) *ᵥ v = 0 := by
      rw [pow_add, ← mulVec_mulVec, hv, mulVec_zero]
    rwa [add_comm, ← hn] at h0
  rw [sq, ← mulVec_mulVec, mulVec_mulVec v, eq, ← mulVec_mulVec,
    mulVec_mulVec _ (U - 1), eq, ← mulVec_mulVec, mulVec_mulVec v, ← sq, h2, mulVec_zero]

/-- The image of every power kernel lies in the indicated weight step. -/
theorem Frame.weights (A B : GL Ix ℚ) (R : Operator ℚ)
    (hr : (action A B).val * R = (action F.T⁻¹ F.T⁻¹).val * (action A B).val) (k : ℕ) :
    (LinearMap.ker ((R.map j - 1)^k).mulVecLin).map
      ((projection F.N A B).map j).mulVecLin ≤ kW ((k : ℤ) - 1) := by
  by_cases hk : k ≤ 2
  · rintro _ ⟨v,hv,rfl⟩
    change (R.map j - 1)^k *ᵥ v = 0 at hv
    by_cases hz : k = 0
    · simp [hz] at hv
      rw [hv, map_zero]
      exact zero_mem _
    have hw : kW ((k : ℤ) - 1) = lineW := by
      unfold kW
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have h := congrArg (fun M : Operator ℚ => M.map j) hr
    rw [Matrix.map_mul, Matrix.map_mul, map_action j F.T⁻¹ F.T⁻¹, map_inv] at h
    rw [hw, mulVecLin_apply, projection, Matrix.map_mul, map_pair, F.complex_N,
      ← mulVec_mulVec]
    exact kernel_line _ (GeneralLinearGroup.map j F.T) F.rational F.A.square _
      (square_kernel _ _ _ h v hk hv)
  unfold kW
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact le_top

variable {D U : Hall} {e : Edge D.A U.A} {f g : Pass U (line E).H} {s : D.Pt}

/-- Both fields of the turn condition for any rational lift of
dyadic inertia, using the same changes as in comparison. -/
theorem Frame.turn [Current] (C : Coordinate e f) (C' : Coordinate e g)
    (p : MarkedRay U e s.toRingHom) {c d : ℂ}
    (hc : Complex.exp c = s (e.base C.u)) (hd : Complex.exp d = s (e.base C'.u))
    {A B : GL Ix ℚ} (ha : F.A.Changes p f (C.value p) c A)
    (hb : F.A.Changes p g (C'.value p) d B) (R : Operator ℚ)
    (hr : (action ((V.toArithmeticSystem.pull f).tr _ _ p.inertia)
      ((V.toArithmeticSystem.pull g).tr _ _ p.inertia)).val = R.map ι) :
    projection F.N A B * R = projection F.N A B ∧
      ∀ k : ℕ, (LinearMap.ker ((R.map j - 1)^k).mulVecLin).map
        ((projection F.N A B).map j).mulVecLin ≤ kW ((k : ℤ) - 1) := by
  have h := F.descend A B _ _ (C.inertia p F hc ha) (C'.inertia p F hd hb) R hr
  refine ⟨?_, F.weights A B R h⟩
  rw [projection, Matrix.mul_assoc, h, ← Matrix.mul_assoc, trace_fixed _ _ F.val_T]

end SectionConjecture.LogBound.CurveAnchor.Legendre
