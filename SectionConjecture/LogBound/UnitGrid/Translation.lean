import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Translation and univariate slices

Lemma 23.3 (`lem:mass`), first paragraph. For a prescribed monomial
in the last n variables, extract a polynomial in the first variable.
These are coefficients after translation, including in characteristic p.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {K : Type} [CommRing K] {n : ℕ}

/-- Translate the origin to the specified point. -/
def shift (x : Fin n → K) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => X i + C (x i)

theorem shift_C (x : Fin n → K) (a : K) : shift x (C a) = C a := by
  simp [shift]

theorem shift_X (x : Fin n → K) (i : Fin n) : shift x (X i) = X i + C (x i) := by
  simp [shift]

/-- First translate the coefficients, then the remaining variable. -/
theorem shift_succ (x : Fin (n+1) → K) (P : MvPolynomial (Fin (n+1)) K) :
    finSuccEquiv K n (shift x P) =
      Polynomial.taylor (C (x 0)) ((finSuccEquiv K n P).map
        (shift (fun i => x i.succ)).toRingHom) := by
  have hc (a : K) : finSuccEquiv K n (C a) = Polynomial.C (C a) := by
    simp [finSuccEquiv_apply]
  induction P using MvPolynomial.induction_on with
  | C a => simp [hc]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    cases i using Fin.cases <;>
      simp [map_mul, Polynomial.taylor_mul, shift_X, hc, hp,
        finSuccEquiv_X_zero, finSuccEquiv_X_succ]

/-- Take a fixed monomial in the coefficients. -/
def slice (a : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) K)) : Polynomial K :=
  .ofFinsupp (.ofCoeff (P.coeff.mapRange (fun f => f.coeff a) (by simp)))

theorem slice_coeff (a : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) K)) (i : ℕ) :
    (slice a P).coeff i = (P.coeff i).coeff a := rfl

private theorem slice_add (a : Fin n →₀ ℕ) (P Q : Polynomial (MvPolynomial (Fin n) K)) :
    slice a (P + Q) = slice a P + slice a Q := by
  ext i
  simp only [slice_coeff, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem slice_term (a : Fin n →₀ ℕ) (d : ℕ) (P : MvPolynomial (Fin n) K) :
    slice a (Polynomial.monomial d P) = Polynomial.monomial d (P.coeff a) := by
  ext i
  simp only [slice_coeff, Polynomial.coeff_monomial]
  split <;> simp

/-- Taylor expansion in the first variable commutes with extraction
in the other variables. -/
theorem slice_taylor (a : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) K)) (x : K) :
    slice a (Polynomial.taylor (C x) P) = Polynomial.taylor x (slice a P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, slice_add, hp, hq, slice_add, map_add]
  | monomial d p =>
    rw [slice_term, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.taylor_mul,
      Polynomial.taylor_C, Polynomial.taylor_mul, Polynomial.taylor_C]
    ext i
    rw [slice_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      ← Polynomial.map_X C, ← Polynomial.map_pow, ← Polynomial.map_taylor,
      Polynomial.coeff_map, mul_comm p, coeff_C_mul, mul_comm]

/-- A polynomial in the first variable, obtained by translating
in the remaining variables and taking the coefficient of a. -/
def sectionAt (P : MvPolynomial (Fin (n+1)) K) (x : Fin n → K) (a : Fin n →₀ ℕ) :
    Polynomial K :=
  slice a ((finSuccEquiv K n P).map (shift x).toRingHom)

theorem sectionAt_coeff (P : MvPolynomial (Fin (n+1)) K) (x : Fin n → K)
    (a : Fin n →₀ ℕ) (i : ℕ) :
    (sectionAt P x a).coeff i = (shift x ((finSuccEquiv K n P).coeff i)).coeff a := by
  rw [sectionAt, slice_coeff, Polynomial.coeff_map]
  rfl

/-- The full Taylor coefficient obtained by taking the final
univariate Taylor coefficient. -/
theorem sectionAt_taylor (P : MvPolynomial (Fin (n+1)) K) (x : Fin (n+1) → K)
    (a : Fin n →₀ ℕ) (i : ℕ) :
    (Polynomial.taylor (x 0) (sectionAt P (fun j => x j.succ) a)).coeff i =
      (shift x P).coeff (a.cons i) := by
  rw [sectionAt, ← slice_taylor, slice_coeff, ← shift_succ, finSuccEquiv_coeff_coeff]

end
end SectionConjecture.LogBound.UnitGrid
