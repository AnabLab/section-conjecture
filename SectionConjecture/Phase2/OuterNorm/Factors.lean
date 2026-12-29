import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Extracting the factors in the special fibre of the outer norm equations

The polynomials `P₁` and `U₁` are the quotients of the two special-fibre
polynomials by `J = (X - C a) * (X - C b)`. The argument also applies when
the residue characteristic divides the exponent.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {k : Type*} [Field k] {q : ℕ}

/-- Absorb the constant unit into the first root, then choose the second
root by division so their product is exactly the prescribed polynomial. -/
private theorem split_coprime_polynomial_power [IsAlgClosed k] {A D H : k[X]}
    (hq : 0 < q) (hA : A ≠ 0) (hcop : IsCoprime A D) (hprod : A * D = H ^ q) :
    ∃ Q R : k[X], A = Q ^ q ∧ D = R ^ q ∧ H = Q * R := by
  obtain ⟨T, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq c hq
  let Q := T * C w
  have hQ : A = Q ^ q := by
    dsimp [Q]
    rw [mul_pow, ← map_pow, hw, hc, hu]
  have hd : Q ∣ H := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hq.ne').mp
    exact ⟨D, by rw [← hQ, hprod]⟩
  obtain ⟨R, hR⟩ := hd
  refine ⟨Q, R, hQ, mul_left_cancel₀ hA ?_, hR⟩
  rw [hprod, hR, mul_pow, hQ]

/-- The nonvanishing conditions determine which factor receives each
prescribed linear power. After cancellation the remaining factors are
coprime, so each is a `q`th power. -/
theorem extract_outer_norm_factors [IsAlgClosed k] {a b : k} {P₁ U₁ H₁ : k[X]}
    (hq : 0 < q) (hcop : IsCoprime P₁ U₁)
    (hprod : P₁ * U₁ = ((X - C a) * (X - C b)) ^ (q - 2) * H₁ ^ q)
    (ha : U₁.eval a ≠ 0) (hb : P₁.eval b ≠ 0) :
    ∃ Q R : k[X], P₁ = (X - C a) ^ (q - 2) * Q ^ q ∧
      U₁ = (X - C b) ^ (q - 2) * R ^ q ∧ H₁ = Q * R := by
  have hca : IsCoprime (X - C a) U₁ :=
    (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun h ↦ ha (dvd_iff_isRoot.mp h)
  have hcb : IsCoprime (X - C b) P₁ :=
    (irreducible_X_sub_C b).coprime_iff_not_dvd.mpr fun h ↦ hb (dvd_iff_isRoot.mp h)
  rw [mul_pow] at hprod
  have hpa : (X - C a) ^ (q - 2) ∣ P₁ := by
    apply hca.pow_left.dvd_of_dvd_mul_right
    rw [hprod]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hub : (X - C b) ^ (q - 2) ∣ U₁ := by
    apply hcb.pow_left.dvd_of_dvd_mul_left
    rw [hprod]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨A, hA⟩ := hpa
  obtain ⟨D, hD⟩ := hub
  have hA0 : A ≠ 0 := by
    intro h
    apply hb
    rw [hA, h, mul_zero, eval_zero]
  rw [hA, hD] at hcop hprod
  rw [mul_mul_mul_comm] at hprod
  have hAD : A * D = H₁ ^ q :=
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a))
      (pow_ne_zero _ (X_sub_C_ne_zero b))) hprod
  obtain ⟨Q, R, hQ, hR, hH⟩ := split_coprime_polynomial_power hq hA0
    hcop.of_mul_left_right.of_mul_right_right hAD
  exact ⟨Q, R, by rw [hA, hQ], by rw [hD, hR], hH⟩

/-- Full degree of a quotient gives the degree needed for interpolation. -/
theorem natDegree_outer_norm_factor {a : k} {P₁ Q : k[X]} {d : ℕ}
    (hq : 0 < q) (hP : P₁ ≠ 0) (hQ : P₁ = (X - C a) ^ (q - 2) * Q ^ q)
    (hdeg : P₁.natDegree = (q - 2) + q * d) : Q.natDegree = d := by
  rw [hQ] at hP hdeg
  rw [natDegree_mul (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP),
    natDegree_pow, natDegree_X_sub_C, mul_one, natDegree_pow] at hdeg
  exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hdeg)

end SectionConjecture.Phase2.OuterNorm
