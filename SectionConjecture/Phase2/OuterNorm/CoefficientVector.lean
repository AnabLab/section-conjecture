import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Fintype.Sum

/-!
# Coefficient vectors for the outer norm equations

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*, the
unknown polynomials have prescribed degree bounds. Their coefficient
vectors give coordinates that commute with specialization.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {A : Type*} [CommRing A] {n d : ℕ}

/-- Assemble the polynomial of degree at most n with the given coefficients. -/
noncomputable def ofCoeffs (f : Fin (n + 1) → A) : A[X] :=
  ∑ i, C (f i) * X ^ i.val

/-- This is Mathlib's coefficient-vector construction when equality of
coefficients is decidable. -/
theorem ofCoeffs_eq_ofFn [DecidableEq A] (f : Fin (n + 1) → A) :
    ofCoeffs f = Polynomial.ofFn (n + 1) f := by
  simp only [ofCoeffs, Polynomial.ofFn_eq_sum_monomial, C_mul_X_pow_eq_monomial]

/-- Each coordinate is recovered by reading the corresponding coefficient. -/
@[simp] theorem coeff_ofCoeffs (f : Fin (n + 1) → A) (i : Fin (n + 1)) :
    (ofCoeffs f).coeff i.val = f i := by
  classical
  rw [ofCoeffs_eq_ofFn]
  exact Polynomial.ofFn_coeff_eq_val_of_lt f i.isLt

/-- The coefficient vector allows leading zeroes. -/
theorem natDegree_ofCoeffs_le (f : Fin (n + 1) → A) :
    (ofCoeffs f).natDegree ≤ n := by
  classical
  rw [ofCoeffs_eq_ofFn]
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos n) f)

/-- A polynomial satisfying the bound is recovered from its first n+1 coefficients. -/
theorem ofCoeffs_coeff {p : A[X]} (hp : p.natDegree ≤ n) :
    ofCoeffs (fun i : Fin (n + 1) ↦ p.coeff i.val) = p := by
  classical
  rw [ofCoeffs_eq_ofFn]
  change Polynomial.ofFn (n + 1) (Polynomial.toFn (n + 1) p) = p
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (p := p) (Nat.lt_succ_of_le hp)

/-- Specialization of the coefficients commutes with forming the polynomial. -/
@[simp] theorem map_ofCoeffs {B : Type*} [CommRing B] (φ : A →+* B) (f : Fin (n + 1) → A) :
    (ofCoeffs f).map φ = ofCoeffs (fun i : Fin (n + 1) ↦ φ (f i)) := by
  simp only [ofCoeffs, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]

/-- The coefficients of P₁, B, H₁ and the two affine corrections e and c. -/
abbrev Var (n d : ℕ) :=
  Fin (n + 1) ⊕ Fin (n - d + 1) ⊕ Fin (2 * d + 1) ⊕ Fin 2 ⊕ Fin 2

/-- The high coefficients, two pairs of endpoint equations and the
prescribed evaluations of the two factors. -/
abbrev Eqn (n d : ℕ) :=
  Fin (2 * n + 1) ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin (d + 1) ⊕ Unit

/-- The system is square when the degree bound n - d is nonnegative. -/
theorem card_eqn_eq_card_var (hd : d ≤ n) :
    Fintype.card (Eqn n d) = Fintype.card (Var n d) := by
  simp only [Eqn, Var, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

end SectionConjecture.Phase2.OuterNorm
