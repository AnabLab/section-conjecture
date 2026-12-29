import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Specializing the regular representation at a split fibre

C2.2 of the curve plan on issue #2721: distinct evaluations over a specialization
compute the characteristic polynomial of multiplication, with multiplicities.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial

namespace EvalCharpoly

/-- Evaluate the basis expansion using the common specialization on scalars. -/
lemma eval_sum_repr {R A L I J : Type*} [CommRing R] [CommRing A] [Field L]
    [Algebra R A] [Fintype J] (σ : R →+* L) (v : I → A →+* L)
    (hv : ∀ i, (v i).comp (algebraMap R A) = σ) (b : Module.Basis J R A)
    (i : I) (a : A) :
    v i a = ∑ j, σ (b.repr a j) * v i (b j) := by
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def, map_mul]
  congr 1
  exact congrArg (fun f : R →+* L ↦ f (b.repr a j)) (hv i)

/-- Distinct evaluations remain linearly independent after restriction to a basis. -/
lemma linearIndependent_rows {R A L I J : Type*} [CommRing R] [CommRing A] [Field L]
    [Algebra R A] [Fintype I] [Fintype J] (σ : R →+* L) (v : I → A →+* L)
    (hv : ∀ i, (v i).comp (algebraMap R A) = σ) (hi : Function.Injective v)
    (b : Module.Basis J R A) : LinearIndependent L (fun i j ↦ v i (b j)) := by
  classical
  have hmono : Function.Injective (fun i ↦ (v i).toMonoidHom) := by
    intro i j h
    apply hi
    ext a
    exact congrArg (fun f : A →* L ↦ f a) h
  have hli : LinearIndependent L (fun i a ↦ v i a) :=
    (linearIndependent_monoidHom A L).comp _ hmono
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  apply Fintype.linearIndependent_iff.mp hli c ?_ k
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  conv_lhs =>
    arg 2
    ext i
    rw [eval_sum_repr σ v hv b i a, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  calc
    ∑ i, c i * (σ (b.repr a j) * v i (b j)) =
        σ (b.repr a j) * ∑ i, c i * v i (b j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      have hj : ∑ i, c i * v i (b j) = 0 := by
        simpa using congrFun hc j
      rw [hj, mul_zero]

end EvalCharpoly

/-- A full set of distinct evaluations over a specialization diagonalizes
multiplication. The values of the particular element u may repeat. -/
theorem charpoly_of_evaluations {R A L I : Type} [CommRing R] [Nontrivial R]
    [CommRing A] [Field L] [Fintype I] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    (σ : R →+* L) (v : I → A →+* L)
    (hv : ∀ i, (v i).comp (algebraMap R A) = σ) (hi : Function.Injective v)
    (hc : Module.finrank R A ≤ Fintype.card I) (u : A) :
    Fintype.card I = Module.finrank R A ∧
      (Algebra.lmul R A u).charpoly.map σ = ∏ i, (X - C (v i u)) := by
  classical
  let b₀ := Module.Free.chooseBasis R A
  have hrows := EvalCharpoly.linearIndependent_rows σ v hv hi b₀
  have hcard : Fintype.card I = Module.finrank R A := by
    apply Nat.le_antisymm _ hc
    have h := hrows.fintype_card_le_finrank
    simpa only [Module.finrank_fintype_fun_eq_card,
      ← Module.finrank_eq_card_basis b₀] using h
  refine ⟨hcard, ?_⟩
  let e : Module.Free.ChooseBasisIndex R A ≃ I :=
    Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b₀).symm.trans hcard.symm)
  let b := b₀.reindex e
  let E : Matrix I I L := fun i j ↦ v i (b j)
  let M := LinearMap.toMatrix b b (Algebra.lmul R A u)
  have hE : IsUnit E := Matrix.linearIndependent_rows_iff_isUnit.mp
    (EvalCharpoly.linearIndependent_rows σ v hv hi b)
  have hintertwine : E * M.map σ = Matrix.diagonal (fun i ↦ v i u) * E := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.map_apply, M, LinearMap.toMatrix_apply,
      Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', E]
    change (∑ k, v i (b k) * σ (b.repr (u * b j) k)) = v i u * v i (b j)
    rw [← map_mul]
    simpa only [mul_comm] using (EvalCharpoly.eval_sum_repr σ v hv b i (u * b j)).symm
  obtain ⟨U, hU⟩ := hE
  have hconj : U.val * M.map σ * U.val⁻¹ = Matrix.diagonal (fun i ↦ v i u) := by
    rw [hU, hintertwine, Matrix.mul_assoc]
    simp [← hU]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul R A u) b, ← Matrix.charpoly_map]
  change (M.map σ).charpoly = _
  rw [← Matrix.charpoly_units_conj U, hconj, Matrix.charpoly_diagonal]

end SectionConjecture.LogBound.PlaneAnchor
