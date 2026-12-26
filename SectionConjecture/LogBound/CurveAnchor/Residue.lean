import SectionConjecture.LogBound.CurveAnchor.AnalyticLeg

/-!
# The rational and dyadic residues of the marked Legendre frame

The residue is the difference of the positive turn and the identity.
Its square vanishes over the rationals, so every integral power of
the turn is linear in its exponent.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre.Frame

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open Matrix Filter
open scoped Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Panel 2 (line E).H Ix} (F : Frame V)

/-- The rational residue in the given marking. -/
def N : Square ℚ := F.T.val - 1

/-- The residue in the dyadic representation. -/
def N₂ : Square ℚ_[2] := F.N.map (algebraMap ℚ ℚ_[2])

lemma complex_N : F.N.map (algebraMap ℚ ℂ) = F.A.N := by
  change (algebraMap ℚ ℂ).mapMatrix F.N = _
  rw [N, map_sub, map_one]
  change F.T.val.map (algebraMap ℚ ℂ) - 1 = _
  rw [F.rational, add_sub_cancel_left]

lemma square_N : F.N * F.N = 0 := by
  apply Matrix.map_injective (algebraMap ℚ ℂ).injective
  change (algebraMap ℚ ℂ).mapMatrix _ = (algebraMap ℚ ℂ).mapMatrix _
  rw [map_mul, map_zero]
  change F.N.map (algebraMap ℚ ℂ) * F.N.map (algebraMap ℚ ℂ) = _
  rw [F.complex_N, F.A.square]

lemma square_N₂ : F.N₂ * F.N₂ = 0 := by
  change (algebraMap ℚ ℚ_[2]).mapMatrix F.N * (algebraMap ℚ ℚ_[2]).mapMatrix F.N = _
  rw [← map_mul, F.square_N, map_zero]

lemma val_T : F.T.val = 1 + F.N := (add_sub_cancel _ _).symm

lemma val_inv_T : F.T⁻¹.val = 1 - F.N := by
  apply F.T.isUnit.mul_right_inj.mp
  rw [Units.mul_inv, F.val_T, mul_sub, Matrix.mul_one, Matrix.add_mul,
    Matrix.one_mul, F.square_N, add_zero, add_sub_cancel_right]

/-- Integral powers, allowing winding in both directions. -/
theorem power (k : ℤ) : (F.T ^ k).val = 1 + (k : ℚ) • F.N := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [_root_.zpow_add, _root_.zpow_one, Units.val_mul, ih, F.val_T, Matrix.mul_add,
      Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, F.square_N,
      smul_zero, add_zero, Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
  | pred n ih =>
    rw [_root_.zpow_sub, _root_.zpow_one, Units.val_mul, ih, F.val_inv_T, Matrix.mul_sub, Matrix.mul_one,
      Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, F.square_N, smul_zero, add_zero,
      Int.cast_sub, Int.cast_one, sub_smul, one_smul, add_sub_assoc]

local notation "ι" => GeneralLinearGroup.map (n := Ix) (algebraMap ℚ ℚ_[2])

lemma power₂ (k : ℤ) : (ι (F.T ^ k)).val = 1 + (k : ℚ_[2]) • F.N₂ := by
  change (algebraMap ℚ ℚ_[2]).mapMatrix (F.T ^ k).val = _
  rw [F.power, map_add, map_one]
  congr 1

lemma inverse₂ : (ι F.T⁻¹).val = 1 - F.N₂ := by
  simpa [sub_eq_add_neg] using F.power₂ (-1)

end SectionConjecture.LogBound.CurveAnchor.Legendre.Frame
