import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Inertia on the tensor Hom system

This file proves C2.14 (steps 13–15 of the plan on issue #2721), as stated in issue #3482:
the two inverse turns give inverse tensor inertia in the original ray marking, with the
same column range as the forward turn and the quadratic formula at exponent −1.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped Kronecker

local notation "ψ" => algebraMap ℚ ℚ_[2]

namespace TensorInertia

/-- Inverting a matrix preserves the column range of its difference from the identity. -/
private lemma range_inverse {n : Type} [Fintype n] [DecidableEq n] (F : GL n ℚ) :
    LinearMap.range (F.inv - 1).mulVecLin = LinearMap.range (F.val - 1).mulVecLin := by
  have factor : F.inv - 1 = (F.val - 1) * (-F.inv) := by
    rw [Matrix.mul_neg, Matrix.sub_mul, F.val_inv, Matrix.one_mul]
    abel
  rw [factor, Matrix.mulVecLin_mul]
  apply LinearMap.range_comp_of_range_eq_top
  apply LinearMap.range_eq_top.mpr
  exact Matrix.mulVec_surjective_iff_isUnit.mpr F⁻¹.isUnit.neg

/-- A cubic-zero logarithm gives mutually inverse quadratic turns. -/
private lemma quadratic_inverse {n : Type} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℚ) (cube : N ^ 3 = 0) :
    (1 + N + (2⁻¹ : ℚ) • N ^ 2) *
      (1 + (-1 : ℚ) • N + ((-1 : ℚ) ^ 2 / 2) • N ^ 2) = 1 := by
  have cubic : N * (N * N) = 0 := by
    simpa only [pow_succ, pow_zero, Matrix.one_mul, mul_assoc] using cube
  norm_num
  noncomm_ring
  simp only [cubic, mul_zero, smul_zero, zero_add, add_zero]
  module

end TensorInertia

/-- D and V are positive turns. The actual inertia on the Hom is the inverse
of their tensor turn in the original ray marking. The ranges agree in
either orientation. Every rational reading of inertia uses exponent −1. -/
theorem tensor_inertia [Current] {S U : Hall} {e : Edge S.A U.A} {s : S.Pt}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (a : MarkedRay U e s.toRingHom)
    (X : ArithmeticSystem 2 U n) (Y : ArithmeticSystem 2 U m)
    (D B : GL n ℚ) (V C : GL m ℚ)
    (hx : GeneralLinearGroup.map ψ B * X.tr _ _ a.inertia =
      GeneralLinearGroup.map ψ D⁻¹ * GeneralLinearGroup.map ψ B)
    (hy : GeneralLinearGroup.map ψ C * Y.tr _ _ a.inertia =
      GeneralLinearGroup.map ψ V⁻¹ * GeneralLinearGroup.map ψ C)
    (N : Matrix (n × m) (n × m) ℚ) (cube : N ^ 3 = 0)
    (forward : D.val ⊗ₖ V.invᵀ = 1 + N + (2⁻¹ : ℚ) • N ^ 2) :
    let h := glTens (B, glDual C)
    let F := h⁻¹ * glTens (D, glDual V) * h
    let M := (X.tensor Y.dual).tr _ _ a.inertia
    M = GeneralLinearGroup.map ψ F⁻¹ ∧
      LinearMap.range (F.inv - 1).mulVecLin = LinearMap.range (F.val - 1).mulVecLin ∧
      ∀ T : Matrix (n × m) (n × m) ℚ, M.val = T.map ψ →
        h.val * T = (1 + (-1 : ℚ) • N + ((-1 : ℚ) ^ 2 / 2) • N ^ 2) * h.val := by
  dsimp only
  let h := glTens (B, glDual C)
  let K := glTens (D, glDual V)
  have hx' : X.tr _ _ a.inertia = GeneralLinearGroup.map ψ (B⁻¹ * D⁻¹ * B) := by
    apply (mul_left_cancel (a := GeneralLinearGroup.map ψ B))
    simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] using hx
  have hy' : Y.tr _ _ a.inertia = GeneralLinearGroup.map ψ (C⁻¹ * V⁻¹ * C) := by
    apply (mul_left_cancel (a := GeneralLinearGroup.map ψ C))
    simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] using hy
  have transport : (X.tensor Y.dual).tr _ _ a.inertia =
      GeneralLinearGroup.map ψ (h⁻¹ * K * h)⁻¹ := by
    rw [ArithmeticSystem.tensor_tr, ArithmeticSystem.dual_tr, hx', hy',
      ← map_glDual, ← map_glTens]
    apply congrArg (GeneralLinearGroup.map ψ)
    simp only [h, K, map_mul, map_inv, ← Prod.mk_mul_mk, ← Prod.inv_mk,
      _root_.mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨transport, TensorInertia.range_inverse _, ?_⟩
  intro T reading
  have rational : T = ((h⁻¹ * K * h)⁻¹).val := by
    apply Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective
    exact reading.symm.trans (congrArg Units.val transport)
  rw [rational]
  have inverse : (K⁻¹).val =
      1 + (-1 : ℚ) • N + ((-1 : ℚ) ^ 2 / 2) • N ^ 2 := by
    have fk : K.val = 1 + N + (2⁻¹ : ℚ) • N ^ 2 := forward
    have product := TensorInertia.quadratic_inverse N cube
    rw [← fk] at product
    calc
      (K⁻¹).val = (K⁻¹).val *
          (K.val * (1 + (-1 : ℚ) • N + ((-1 : ℚ) ^ 2 / 2) • N ^ 2)) := by
        rw [product, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  change h.val * ((h⁻¹ * K * h)⁻¹).val = _ * h.val
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, inverse]

end SectionConjecture.LogBound.PlaneAnchor.Transport
