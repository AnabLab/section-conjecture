import SectionConjecture.LogBound.CurveAnchor.LegendreRows
import SectionConjecture.LogBound.KummerPanel.TraceQuotient
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The trace quotient in the ordered Hom basis

In the coefficient L₂ ⊗ L₁ᵛ the first index is the row and the second
is the column. Use this same order for the periods and transports.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence Groups
open OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
open Matrix KummerPanel
open scoped Kronecker

abbrev PairIx := Ix × Ix

variable {R S : Type} [CommRing R] [CommRing S]

/-- The vector of a Hom matrix, in tensor order. -/
def flat (X : Square R) : PairIx → R := Xᵀ.vec

omit [CommRing R] in
lemma flat_surj : Function.Surjective (flat (R := R)) :=
  fun v => ⟨Matrix.of fun i j => v (i,j), rfl⟩

omit [CommRing R] in
lemma flat_inj : Function.Injective (flat (R := R)) :=
  fun _ _ h => transpose_injective (vec_inj.mp h)

/-- Transport from a pair of basis changes, in source then target order. -/
def action (A B : GL Ix R) : GL PairIx R := glTens (B, glDual A)

lemma action_apply (A B : GL Ix R) (X : Square R) :
    (action A B).val *ᵥ flat X = flat (B.val * X * A⁻¹.val) := by
  rw [flat, flat, action, glTens_val]
  change (B.val ⊗ₖ A⁻¹.valᵀ) *ᵥ Xᵀ.vec = _
  rw [kronecker_mulVec_vec, transpose_mul, transpose_mul, Matrix.mul_assoc]

lemma action_pair (A B C D : GL Ix R) :
    action (A * C) (B * D) = action A B * action C D := by
  unfold action
  rw [map_mul glDual, ← map_mul glTens]
  rfl

lemma map_action (φ : R →+* S) (A B : GL Ix R) :
    (action A B).val.map φ =
      (action (GeneralLinearGroup.map φ A) (GeneralLinearGroup.map φ B)).val :=
  congrArg Units.val ((map_glTens φ B (glDual A)).trans (by rw [map_glDual]; rfl))

/-- The two trace functionals in loop, path order. -/
def tracePair (N : Square R) : Matrix Ix PairIx R :=
  Matrix.of fun i j => if i = 0 then N j.2 j.1 else (1 : Square R) j.2 j.1

private lemma trace_row (N X : Square R) :
    (fun j : PairIx => N j.2 j.1) ⬝ᵥ flat X = trace (N * X) := by
  simp only [dotProduct, Fintype.sum_prod_type, flat, vec, transpose_apply, trace,
    diag_apply, mul_apply]
  rw [Finset.sum_comm]

lemma tracePair_apply (N X : Square R) :
    tracePair N *ᵥ flat X = quotient N X := by
  ext i
  fin_cases i
  · exact trace_row N X
  simpa only [Matrix.one_mul] using! trace_row 1 X

lemma map_pair (φ : R →+* S) (N : Square R) :
    (tracePair N).map φ = tracePair (N.map φ) := by
  ext i j
  fin_cases i <;> simp [tracePair, Matrix.one_apply]

/-- Correct both markings and then project to the trace quotient. -/
def projection (N : Square R) (A B : GL Ix R) : Matrix Ix PairIx R :=
  tracePair N * (action A B).val

lemma projection_apply (N : Square R) (A B : GL Ix R) (X : Square R) :
    projection N A B *ᵥ flat X = quotient N (B.val * X * A⁻¹.val) := by
  rw [projection, ← mulVec_mulVec, action_apply, tracePair_apply]

lemma map_projection (φ : R →+* S) (N : Square R) (A B : GL Ix R) :
    (projection N A B).map φ =
      projection (N.map φ) (GeneralLinearGroup.map φ A) (GeneralLinearGroup.map φ B) := by
  rw [projection, projection, Matrix.map_mul, map_pair, map_action]

private lemma witness (N : Square ℚ) (hn : N ≠ 0) :
    ∃ X : Square ℚ, trace (N * X) ≠ 0 := by
  by_contra! h
  apply hn
  ext i j
  simpa [trace_mul_single] using h (single j i 1)

/-- Surjectivity over the rationals, regardless of cusp width. -/
theorem tracePair_onto (N : Square ℚ) (hn : N ≠ 0) (hN : N * N = 0) :
    Function.Surjective (tracePair N).mulVec := by
  have tr0 : trace N = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, (sq N).trans hN⟩).eq_zero
  obtain ⟨X, hx⟩ := witness N hn
  intro v
  let Y := (v 0 / trace (N * X)) • X
  have hY : trace (N * Y) = v 0 := by
    dsimp only [Y]
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  refine ⟨flat (Y + ((v 1 - trace Y) / 2) • 1), ?_⟩
  rw [tracePair_apply]
  ext i
  fin_cases i <;> simp [quotient, Matrix.mul_add, trace_add, trace_smul,
    hY, tr0, trace_one, Ix]

theorem projection_onto (N : Square ℚ) (hn : N ≠ 0) (hN : N * N = 0)
    (A B : GL Ix ℚ) : Function.Surjective (projection N A B).mulVec := by
  intro v
  obtain ⟨x,hx⟩ := tracePair_onto N hn hN v
  refine ⟨(action A B)⁻¹.val *ᵥ x, ?_⟩
  rw [projection, ← mulVec_mulVec, mulVec_mulVec _ (action A B).val, Units.mul_inv, one_mulVec, hx]

end SectionConjecture.LogBound.CurveAnchor.Legendre
