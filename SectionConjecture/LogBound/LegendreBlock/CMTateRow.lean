import SectionConjecture.LogBound.LegendreBlock.TateVariation
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinaryPairing
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The CM vector and covector for the scalar Legendre blocks

Fxstart 10–26, [S] 8297–8353. In the divided-power basis the covector
attached to an endomorphism J evaluates on a pure tensor as the a-th
power of det(v, Jv). Its coordinates are ordinary polynomial coefficients.
We keep the change of marking, arithmetic intertwining and comparison
hypotheses explicit.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Modularity.Pat Groups Matrix

section Binary
open Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

/-- Coefficients in the chart v = (1,X). -/
def cmRow (a : ℕ) (J : DP.Mat R) : DP.Col (2*a) R := fun i =>
  ((C (J 1 0) + C (J 1 1 - J 0 0) * X - C (J 0 1) * X^2)^a).coeff i.val

theorem cmRow_map (a : ℕ) (J : DP.Mat R) (f : R →+* S) :
    f ∘ cmRow a J = cmRow a (J.map f) := by
  funext i
  rw [Function.comp_apply, cmRow, ← Polynomial.coeff_map]
  simp [cmRow]

theorem cmRow_ne_zero (a : ℕ) (J : DP.Mat ℚ) (sq : J ^ 2 = -1) :
    cmRow a J ≠ 0 := by
  have ne : J 1 0 ≠ 0 := by
    intro h
    have e := congrArg (fun A : DP.Mat ℚ => A 0 0) sq
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, h] at e
    nlinarith [sq_nonneg (J 0 0)]
  have lead : cmRow a J 0 = (J 1 0)^a := by
    simp [cmRow, coeff_zero_eq_eval_zero]
  intro zero
  exact pow_ne_zero a ne (lead.symm.trans (congrFun zero 0))

/-- Multiplying homogeneous binary forms adds their second-coordinate
indices. Keep the formula valid after any change of scalars so that we
can recover the row by testing on the polynomial column. -/
private lemma quadratic_power (a : ℕ) (w : DP.Col 2 R) :
    ∃ u : DP.Col (2*a) R, ∀ {T : Type} [CommRing T] (f : R →+* T) (v : Fin 2 → T),
      (f ∘ u) ⬝ᵥ DP.pure (2*a) v = ((f ∘ w) ⬝ᵥ DP.pure 2 v)^a := by
  induction a with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    intro T _ f v
    simp [dotProduct, DP.pure, Fin.sum_univ_succ]
  | succ a ih =>
    obtain ⟨u, hu⟩ := ih
    let b (i : Fin (2*a+1)) (j : Fin 3) : Fin (2*(a+1)+1) :=
      ⟨i.val + j.val, by omega⟩
    let z : DP.Col (2*(a+1)) R := ∑ i, ∑ j, Pi.single (b i j) (u i * w j)
    refine ⟨z, ?_⟩
    intro T _ f v
    have e : f ∘ z = ∑ i, ∑ j, Pi.single (b i j) (f (u i) * f (w j)) := by
      funext k
      simp [z, Pi.single_apply, apply_ite f]
    rw [e, pow_succ, ← hu f v]
    simp only [sum_dotProduct, single_dotProduct]
    simp only [dotProduct]
    rw [Finset.sum_mul]
    simp only [Function.comp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have sub : 2*(a+1) - (i.val + j.val) = (2*a - i.val) + (2 - j.val) := by omega
    simp only [DP.pure, b, sub, pow_add]
    ring

private lemma coeff_pure_X {m : ℕ} (u : DP.Col m R) (i : Fin (m+1)) :
    ((C ∘ u) ⬝ᵥ DP.pure m ![1, X]).coeff i.val = u i := by
  simp [dotProduct, DP.pure, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
    Fin.val_inj, mul_ite, eq_comm]

/-- Evaluation on any pure tensor, including those with first coordinate zero. -/
theorem cmRow_pure (a : ℕ) (J : DP.Mat R) (f : R →+* S) (v : Fin 2 → S) :
    (f ∘ cmRow a J) ⬝ᵥ DP.pure (2*a) v =
      (v 0 * (J.map f *ᵥ v) 1 - v 1 * (J.map f *ᵥ v) 0)^a := by
  let w : DP.Col 2 R := ![J 1 0, J 1 1 - J 0 0, -J 0 1]
  obtain ⟨u, hu⟩ := quadratic_power a w
  have chart : (C ∘ w) ⬝ᵥ DP.pure 2 ![1, X] =
      C (J 1 0) + C (J 1 1 - J 0 0) * X - C (J 0 1) * X^2 := by
    simp [w, dotProduct, Fin.sum_univ_succ, DP.pure] <;> ring
  have eq : cmRow a J = u := by
    funext i
    rw [cmRow, ← chart, ← hu C ![1, X], coeff_pure_X]
  rw [eq, hu]
  apply congrArg (fun x : S => x ^ a)
  simp [w, mulVec, dotProduct, Fin.sum_univ_succ, DP.pure] <;> ring

private lemma cm_wedge (J K A : DP.Mat R) (h : K * A = A * J) (v : Fin 2 → R) :
    (A *ᵥ v) 0 * (K *ᵥ (A *ᵥ v)) 1 - (A *ᵥ v) 1 * (K *ᵥ (A *ᵥ v)) 0 =
      A.det * (v 0 * (J *ᵥ v) 1 - v 1 * (J *ᵥ v) 0) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
  simp only [det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Intertwining sends the CM row to the original row times the
a-th power of the determinant. This needs no invertibility assumption. -/
theorem cmRow_natural (a : ℕ) (J K A : DP.Mat R) (h : K * A = A * J) :
    cmRow a K ᵥ* DP.mat (2*a) A = A.det ^ a • cmRow a J := by
  have left : C ∘ (cmRow a K ᵥ* DP.mat (2*a) A) =
      (C ∘ cmRow a K) ᵥ* DP.mat (2*a) (A.map C) := by
    rw [DP.mat_map]
    funext i
    exact RingHom.map_vecMul C (DP.mat (2*a) A) (cmRow a K) i
  have right : C ∘ (A.det ^ a • cmRow a J) = (A.map C).det ^ a • (C ∘ cmRow a J) := by
    funext i
    simp [Matrix.det_fin_two]
  have square : K.map C * A.map C = A.map C * J.map C := by
    apply Matrix.ext
    intro i j
    simpa only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply] using
      congrArg (fun M : DP.Mat R => C (M i j)) h
  have test : (C ∘ (cmRow a K ᵥ* DP.mat (2*a) A)) ⬝ᵥ DP.pure (2*a) ![1, X] =
      (C ∘ (A.det ^ a • cmRow a J)) ⬝ᵥ DP.pure (2*a) ![1, X] := by
    rw [left, right, ← dotProduct_mulVec, DP.mat_pure, cmRow_pure, smul_dotProduct,
      smul_eq_mul, cmRow_pure, cm_wedge _ _ _ square, mul_pow]
  funext i
  simpa only [coeff_pure_X] using congrArg (fun p : R[X] => p.coeff i.val) test

/-- The cyclotomic factor in the Tate twist cancels the determinant. -/
theorem cmRow_dual (a : ℕ) (J K A : DP.Mat R) (h : K * A = A * J)
    (c : R) (hc : c * A.det = 1) (M : GL (Fin (2*a+1)) R)
    (val : M.val = c ^ a • DP.mat (2*a) A) :
    (glDual M).val *ᵥ cmRow a J = cmRow a K := by
  have e : cmRow a K ᵥ* M.val = cmRow a J := by
    rw [val, vecMul_smul, cmRow_natural a J K A h, smul_smul, ← mul_pow, hc, one_pow, one_smul]
  rw [glDual_val, mulVec_transpose, ← e, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, vecMul_one]

/-- A CM endomorphism preserving the first basis line gives a form
divisible by X^a in the de Rham chart. -/
theorem cmRow_of_lt (a : ℕ) (J : DP.Mat R) (upper : J 1 0 = 0)
    (i : Fin (2*a+1)) (lt : i.val < a) : cmRow a J i = 0 := by
  have e : C (J 1 0) + C (J 1 1 - J 0 0) * X - C (J 0 1) * X^2 =
      (C (J 1 1 - J 0 0) - C (J 0 1) * X) * X := by
    rw [upper, map_zero]
    ring
  rw [cmRow, e, mul_pow, coeff_mul_X_pow', if_neg (not_le_of_gt lt)]

end Binary

section Column

open BinarySym Finset
variable {R S : Type} [CommRing R] [CommRing S]

/-- Clear the diagonal multiplicities of the divided-power pairing
with one common factor, independent of the mark. This works integrally
even when the factorials are not units at the digit prime. -/
def cmColumn (a : ℕ) (J : DP.Mat R) : DP.Col (2*a) R := fun i =>
  (∏ j ∈ univ.erase i, (multiplicity j : R)) * cmRow a Jᵀ i

theorem cmColumn_map (a : ℕ) (J : DP.Mat R) (f : R →+* S) :
    f ∘ cmColumn a J = cmColumn a (J.map f) := by
  funext i
  rw [Function.comp_apply, cmColumn, cmColumn, map_mul, map_prod]
  simp only [map_natCast]
  exact congrArg (_ * ·) (congrFun (cmRow_map a Jᵀ f) i)

private theorem mass_cmColumn (a : ℕ) (J : DP.Mat R) :
    mass (2*a) *ᵥ cmColumn a J =
      (∏ j : Fin (2*a+1), (multiplicity j : R)) • cmRow a Jᵀ := by
  funext i
  rw [mass, mulVec_diagonal, cmColumn, ← mul_assoc,
    mul_prod_erase univ (fun j => (multiplicity j : R)) (mem_univ i)]
  rfl

/-- As for the row, a rational complex structure gives a nonzero
section. No primitivity assertion is needed here. -/
theorem cmColumn_ne_zero (a : ℕ) (J : DP.Mat ℚ) (sq : J ^ 2 = -1) :
    cmColumn a J ≠ 0 := by
  have tr : Jᵀ ^ 2 = -1 := by rw [← transpose_pow, sq, transpose_neg, transpose_one]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (cmRow_ne_zero a Jᵀ tr)
  intro eq
  have hp : (∏ j ∈ univ.erase i, (multiplicity j : ℚ)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (multiplicity_pos j).ne'
  exact mul_ne_zero hp (show cmRow a Jᵀ i ≠ 0 from hi) (congrFun eq i)

variable [IsDomain R] [CharZero R]

private lemma mass_cancel {m : ℕ} {u v : DP.Col m R}
    (h : mass m *ᵥ u = mass m *ᵥ v) : u = v := by
  funext i
  apply mul_left_cancel₀ (show (multiplicity i : R) ≠ 0 by
    exact_mod_cast (multiplicity_pos i).ne')
  simpa only [mass, mulVec_diagonal] using congrFun h i

/-- Apply the covector identity on transposes before cancelling the
multiplicities in the original characteristic-zero lattice. -/
theorem cmColumn_natural (a : ℕ) (J K A : DP.Mat R) (h : K * A = A * J) :
    DP.mat (2*a) A *ᵥ cmColumn a J = A.det ^ a • cmColumn a K := by
  have tr : (DP.mat (2*a) Aᵀ)ᵀ * mass (2*a) = mass (2*a) * DP.mat (2*a) A := by
    rw [transpose_mat_mass, transpose_transpose]
  have ht : Jᵀ * Aᵀ = Aᵀ * Kᵀ := by rw [← transpose_mul, ← transpose_mul, h]
  apply mass_cancel
  rw [mulVec_mulVec, ← tr, ← mulVec_mulVec, mass_cmColumn, mulVec_smul,
    mulVec_transpose, cmRow_natural a Kᵀ Jᵀ Aᵀ ht, det_transpose, mulVec_smul, mass_cmColumn]
  exact smul_comm _ _ _

/-- The column and row descend together under the same square. -/
theorem cm_transport (a : ℕ) (J K A : DP.Mat R) (h : K * A = A * J)
    (c : R) (hc : c * A.det = 1) (M : GL (Fin (2*a+1)) R)
    (val : M.val = c ^ a • DP.mat (2*a) A) :
    M.val *ᵥ cmColumn a J = cmColumn a K ∧
    (glDual M).val *ᵥ cmRow a J = cmRow a K := by
  refine ⟨?_, cmRow_dual a J K A h c hc M val⟩
  rw [val, smul_mulVec, cmColumn_natural a J K A h, smul_smul, ← mul_pow, hc,
    one_pow, one_smul]

end Column

section Legendre

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Coeff (LegendreFamily.line E).H (Fin 2)}

local notation "L" => (LegendreFamily.line E).H

/-- The simultaneous arithmetic transport of the weight-zero Legendre block
in two Betti markings, given the rank-two CM square and determinant. -/
theorem cmPair_tr (spec : LegendreFamily.Spec V) (a : ℕ)
    (s t : (L).Mark) (r : (L).Route ((L).loc s) ((L).loc t)) (J K : DP.Mat ℚ)
    (square : K.map (algebraMap ℚ ℚ_[2]) * (V.tr s t r).val =
      (V.tr s t r).val * J.map (algebraMap ℚ ℚ_[2]))
    (det : algebraMap ℤ_[2] ℚ_[2] ((L).chi 2 r).val * (V.tr s t r).val.det = 1) :
    let W := (Coeff.plus^[a]) (V.sym (2*a))
    (W.tr s t r).val *ᵥ (algebraMap ℚ ℚ_[2] ∘ cmColumn a J) =
      algebraMap ℚ ℚ_[2] ∘ cmColumn a K ∧
    (W.toArithmeticSystem.dual.tr s t r).val *ᵥ (algebraMap ℚ ℚ_[2] ∘ cmRow a J) =
      algebraMap ℚ ℚ_[2] ∘ cmRow a K := by
  dsimp only
  rw [ArithmeticSystem.dual_tr, cmRow_map, cmRow_map, cmColumn_map, cmColumn_map]
  exact cm_transport a _ _ _ square _ det _ ((tate_variation spec a).2.2.2.2.2.2 s t r)

/-- Changes of marking with determinant one require no Tate factor. -/
theorem cmPair_shift (spec : LegendreFamily.Spec V) (a : ℕ)
    (s t : (L).Mark) (e : (L).loc s = (L).loc t) (J K : DP.Mat ℚ)
    (square : K * (V.shift s t e).val = (V.shift s t e).val * J)
    (det : (V.shift s t e).val.det = 1) :
    let W := (Coeff.plus^[a]) (V.sym (2*a))
    (W.shift s t e).val *ᵥ cmColumn a J = cmColumn a K ∧
    (W.toArithmeticSystem.dual.shift s t e).val *ᵥ cmRow a J = cmRow a K := by
  dsimp only
  rw [ArithmeticSystem.dual_shift]
  refine cm_transport a J K _ square 1 (by rw [one_mul, det]) _ ?_
  rw [one_pow, one_smul]
  exact (tate_variation spec a).2.2.2.2.2.1 s t e

private lemma cm_period_scale {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    (U : Coeff H n) (k : ℕ) (s : H.Mark) :
    ∃ c : ℂ, ((Coeff.plus^[k] U).P s).val = c • (U.P s).val := by
  induction k with
  | zero => exact ⟨1, (one_smul ℂ _).symm⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Function.iterate_succ_apply', Coeff.plus_P_val, hc, smul_smul]
    exact ⟨_, rfl⟩

/-- The dual Hodge condition follows from preservation of the holomorphic
line by the de Rham endomorphism in the comparison square. -/
theorem cmRow_flag (spec : LegendreFamily.Spec V) (a : ℕ) (s : (L).Mark)
    (J : DP.Mat ℚ) (D : DP.Mat ℂ)
    (square : J.map (algebraMap ℚ ℂ) * (V.P s).val = (V.P s).val * D)
    (upper : D 1 0 = 0) :
    let W := (Coeff.plus^[a]) (V.sym (2*a))
    ∀ y ∈ W.flag s 1, (algebraMap ℚ ℂ ∘ cmRow a J) ⬝ᵥ y = 0 := by
  dsimp only
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨c, hc⟩ := cm_period_scale (V.sym (2*a)) a s
  rw [Matrix.mulVecLin_apply, hc, Coeff.sym_P, BinarySym.gl_val, smul_mulVec,
    dotProduct_smul, cmRow_map, dotProduct_mulVec, cmRow_natural a D _ _ square, smul_dotProduct]
  have hz : cmRow a D ⬝ᵥ u = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases lt : i.val < a
    · rw [cmRow_of_lt a D upper i lt, zero_mul]
    · have z : u i = 0 := hu i (by
        rw [(tate_variation spec a).2.2.2.1 i]
        omega)
      rw [z, mul_zero]
  rw [hz, smul_zero, smul_zero]

end Legendre
end SectionConjecture.LogBound.LegendreBlock
end
