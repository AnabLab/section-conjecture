import SectionConjecture.LogBound.PeriodFlags.ProductRelations
import SectionConjecture.LogBound.ShortTranslations.Affine
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Affine substitution via the signed multiplication matrix

For #2720, trperiod 1059–1073. Work in the formal polynomial ring, so
the computation applies to finite digit rings too. The boundary letter
represents minus one, including for terms below the degree bound.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags.ProductRelations

open MvPolynomial Matrix
open scoped Kronecker

variable {h m : ℕ} {S : Type} [CommRing S]

/-- Signed multiplication in the monomial basis over the coefficient ring. -/
def stepMatrix (S : Type) [CommRing S] (h m : ℕ) :
    Matrix (Request h (m+1)) (Request h m × (Unit ⊕ Fin h)) S :=
  Matrix.of fun ν p => if ν = step p then (match p.2 with
    | .inl _ => -1
    | .inr _ => 1) else 0

/-- Apply each column to a family of polynomials. -/
def expandColumns {I J : Type} [Fintype I] (M : Matrix I J S)
    (p : I → MvPolynomial (Fin h) S) (j : J) : MvPolynomial (Fin h) S :=
  ∑ i, C (M i j) * p i

private theorem expand_mul {I J L : Type} [Fintype I] [Fintype J]
    (M : Matrix I J S) (N : Matrix J L S) (p : I → MvPolynomial (Fin h) S) :
    expandColumns (M * N) p = expandColumns N (expandColumns M p) := by
  funext j
  simp only [expandColumns, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm (C (M b a)), mul_assoc]

private theorem expand_tensor {I J L D : Type} [Fintype I] [Fintype L]
    (M : Matrix I J S) (N : Matrix L D S)
    (p : I → MvPolynomial (Fin h) S) (q : L → MvPolynomial (Fin h) S) (j : J) (d : D) :
    expandColumns (M ⊗ₖ N) (fun z => p z.1 * q z.2) (j, d) =
      expandColumns M p j * expandColumns N q d := by
  simp only [expandColumns, Fintype.sum_prod_type, Matrix.kronecker_apply, map_mul,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ac_rfl

/-- The affine slice sends the boundary vector to minus one. -/
def letter (S : Type) [CommRing S] (h : ℕ) : Unit ⊕ Fin h → MvPolynomial (Fin h) S
  | .inl _ => -1
  | .inr i => X i

/-- Ordinary monomial associated to a request. -/
def mono (S : Type) [CommRing S] {h m : ℕ} (ν : Request h m) : MvPolynomial (Fin h) S :=
  monomial (Finsupp.equivFunOnFinite.symm ν.exp) 1

private theorem expand_step (p : Request h (m+1) → MvPolynomial (Fin h) S)
    (ν : Request h m) (i : Unit ⊕ Fin h) :
    expandColumns (stepMatrix S h m) p (ν, i) =
      match i with
      | .inl u => -p (step (ν, .inl u))
      | .inr j => p (step (ν, .inr j)) := by
  cases i <;> simp [expandColumns, stepMatrix, apply_ite, ite_mul]

private theorem expand_mono :
    expandColumns (stepMatrix S h m) (mono S) =
      fun p => mono S p.1 * letter S h p.2 := by
  funext p
  rcases p with ⟨ν, u | j⟩
  · cases u
    rw [expand_step]
    simp only [letter, mul_neg, mul_one]
    rfl
  · rw [expand_step]
    have eq : Finsupp.equivFunOnFinite.symm (step (ν, .inr j)).exp =
        Finsupp.equivFunOnFinite.symm ν.exp + Finsupp.single j 1 := by
      ext i
      simp [step, Pi.single_apply, Finsupp.single_apply, eq_comm]
    simp only [mono, eq, monomial_add_single, pow_one, letter]

/-- A commuting square for the signed product implies the substitution
law on the next degree, including the monomials below the degree bound. -/
theorem expand_succ (M : Matrix (Request h m) (Request h m) S)
    (A : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) S)
    (N : Matrix (Request h (m+1)) (Request h (m+1)) S)
    (square : N * stepMatrix S h m = stepMatrix S h m * (M ⊗ₖ A))
    (φ : Fin h → MvPolynomial (Fin h) S)
    (hm : ∀ p, expandColumns M (mono S) p = aeval φ (mono S p))
    (ha : ∀ i, expandColumns A (letter S h) i = aeval φ (letter S h i)) :
    ∀ q, expandColumns N (mono S) q = aeval φ (mono S q) := by
  intro q
  obtain ⟨⟨p, i⟩, rfl⟩ := step_surjective h m q
  have e := congrArg (fun L => expandColumns L (mono S) (p, i)) square
  change expandColumns (N * _) _ _ = expandColumns (_ * _) _ _ at e
  rw [expand_mul, expand_mul, expand_mono, expand_tensor, hm, ha, ← map_mul,
    ← show expandColumns (stepMatrix S h m) (mono S) (p, i) =
      mono S p * letter S h i from congrFun expand_mono (p, i), expand_step, expand_step] at e
  cases i <;> simpa only [map_neg, neg_inj] using e

/-- With the boundary column fixed, the top row contributes the
negative displacement and the remaining columns give the linear part. -/
theorem expand_letter (A : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) S)
    (fixed : ∀ j, A j (.inl ()) = if j = .inl () then 1 else 0) :
    ∀ i, expandColumns A (letter S h) i =
      aeval (ShortTranslations.affine (A.submatrix Sum.inr Sum.inr)ᵀ
        (fun j => -A (.inl ()) (.inr j))) (letter S h i) := by
  rintro (u | j)
  · cases u
    simp [expandColumns, fixed, apply_ite, ite_mul, letter]
  · simp only [expandColumns, Fintype.sum_sum_type, Fintype.sum_unique, letter,
      mul_neg, mul_one, aeval_X, ShortTranslations.affine, Pi.add_apply, Function.comp_apply,
      map_neg]
    rw [add_comm]
    rfl

/-- Extend the identities on the columns to all ordinary coefficients. -/
theorem expand_apply (M : Matrix (Request h m) (Request h m) S)
    (φ : Fin h → MvPolynomial (Fin h) S)
    (hm : ∀ p, expandColumns M (mono S) p = aeval φ (mono S p)) (x : Request h m → S) :
    ∑ p, (M *ᵥ x) p • mono S p = aeval φ (∑ p, x p • mono S p) := by
  simp only [Matrix.mulVec, dotProduct, smul_eq_C_mul, map_sum, map_mul, aeval_C,
    algebraMap_eq, ← hm, expandColumns, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_comm (C (M q p)), mul_assoc]

/-- The degree-zero panel gives the constant polynomial. -/
theorem expand_zero (φ : Fin h → MvPolynomial (Fin h) S) (p : Request h 0) :
    expandColumns (1 : Matrix (Request h 0) (Request h 0) S) (mono S) p =
      aeval φ (mono S p) := by
  have eq : Finsupp.equivFunOnFinite.symm p.exp = 0 := by
    ext i
    exact Nat.eq_zero_of_le_zero (p.exp_le i)
  simp [expandColumns, Matrix.one_apply, apply_ite, ite_mul, mono, eq]

end SectionConjecture.LogBound.PeriodFlags.ProductRelations
