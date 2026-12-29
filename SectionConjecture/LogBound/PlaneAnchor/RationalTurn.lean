import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NoncommRing

/-!
# Rational turn presentations and dyadic inverse inertia

This file proves C2.13 of the plan on issue #2721, as stated in issue #3139:
a rational quotient by the image of a turn minus the identity has rational splitting
witnesses satisfying the inverse-turn identities after mapping to the dyadic numbers.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Matrix
open scoped Matrix

namespace RationalTurn

/-- Lift a matrix through a linear map by lifting each of its columns. -/
private lemma range_lift {a b c : Type} [Fintype a]
    (M : Matrix b a ℚ) (B : Matrix b c ℚ)
    (h : ∀ j, (fun k ↦ B k j) ∈ LinearMap.range M.mulVecLin) :
    ∃ A, M * A = B := by
  choose v hv using h
  exact ⟨Matrix.of fun i j ↦ v j i, Matrix.ext fun i j ↦ congrFun (hv j) i⟩

end RationalTurn

/-- Split at the rational turn and pass to the actual dyadic inverse-turn convention. -/
theorem split_inverse_turn {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (q : Matrix m n ℚ) (T : GL n ℚ)
    (onto : Function.Surjective q.mulVec)
    (coinv : LinearMap.ker q.mulVecLin = LinearMap.range (T.val - 1).mulVecLin) :
    let ψ := algebraMap ℚ ℚ_[2]
    let Q := q.map ψ
    let M := (GeneralLinearGroup.map ψ T)⁻¹.val
    ∃ (i : Matrix n m ℚ) (A : Matrix n n ℚ),
      Q * i.map ψ = 1 ∧ Q * M = Q ∧ 1 - i.map ψ * Q = (M - 1) * A.map ψ := by
  classical
  dsimp only
  obtain ⟨i, hi⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  have hfix : q * T.val = q := by
    rw [← sub_eq_zero, show q * T.val - q = q * (T.val - 1) by
      rw [Matrix.mul_sub, Matrix.mul_one]]
    ext a j
    have hc : (fun k ↦ (T.val - 1) k j) ∈ LinearMap.ker q.mulVecLin := by
      rw [coinv]
      exact ⟨fun k ↦ (1 : Matrix n n ℚ) k j, congrFun
        (congrArg Matrix.transpose (Matrix.mul_one (T.val - 1))) j⟩
    exact congrFun (LinearMap.mem_ker.mp hc) a
  have hker : q * (1 - i * q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hi, Matrix.one_mul, sub_self]
  obtain ⟨B, hB⟩ := RationalTurn.range_lift (T.val - 1) (1 - i * q) fun j ↦ by
    rw [← coinv]
    exact LinearMap.mem_ker.mpr (congrFun (congrArg Matrix.transpose hker) j)
  have hinv : q * T⁻¹.val = q := by
    calc
      q * T⁻¹.val = (q * T.val) * T⁻¹.val := by rw [hfix]
      _ = q := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hdec : 1 - i * q = (T⁻¹.val - 1) * (-(T.val * B)) := by
    rw [← hB, Matrix.mul_neg, Matrix.sub_mul, ← Matrix.mul_assoc, Matrix.sub_mul,
      Units.inv_mul]
    noncomm_ring
  let ψ := algebraMap ℚ ℚ_[2]
  have hmap : (GeneralLinearGroup.map ψ T)⁻¹.val = T⁻¹.val.map ψ := by
    rw [← map_inv]
    rfl
  refine ⟨i, -(T.val * B), ?_, ?_, ?_⟩
  · simpa only [Matrix.map_mul, Matrix.map_one ψ (map_zero ψ) (map_one ψ)] using
      congrArg (fun Z ↦ Z.map ψ) hi
  · rw [hmap, ← Matrix.map_mul, hinv]
  · rw [hmap]
    simpa only [Matrix.map_mul, Matrix.map_sub ψ (map_sub ψ),
      Matrix.map_one ψ (map_zero ψ) (map_one ψ)] using congrArg (fun Z ↦ Z.map ψ) hdec

end SectionConjecture.LogBound.PlaneAnchor.Transport
