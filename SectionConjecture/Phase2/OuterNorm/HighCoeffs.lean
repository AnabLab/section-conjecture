import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Coefficient equations for the outer norm identity

The coefficients in degrees four through the degree bound leave a polynomial
of degree at most three. The values and first derivatives at two distinct
points determine this remainder in every characteristic.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {k : Type*} [Field k]

/-- Differentiating after removing one linear factor detects the second. -/
theorem sq_X_sub_C_dvd_of_eval_derivative {f : k[X]} {s : k}
    (hs : f.eval s = 0) (hs' : f.derivative.eval s = 0) :
    (X - C s) ^ 2 ∣ f := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot s from hs)
  have hgs : g.eval s = 0 := by
    rw [hg, derivative_mul, derivative_X_sub_C] at hs'
    simpa using hs'
  rw [hg, pow_two]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr (show g.IsRoot s from hgs))

/-- The high coefficient equations and both pairs of value and derivative
equations force the polynomial identity. -/
theorem eq_zero_of_high_coeffs {a b : k} (hab : a ≠ b) {n : ℕ} {f : k[X]}
    (hdeg : f.natDegree ≤ 2 * n + 4)
    (hc : ∀ i : Fin (2 * n + 1), f.coeff (i.val + 4) = 0)
    (ha : f.eval a = 0) (ha' : f.derivative.eval a = 0)
    (hb : f.eval b = 0) (hb' : f.derivative.eval b = 0) :
    f = 0 := by
  have hsmall : f.natDegree < 4 := by
    by_contra h
    let i : Fin (2 * n + 1) := ⟨f.natDegree - 4, by omega⟩
    have hi : i.val + 4 = f.natDegree := by dsimp [i]; omega
    have hz := hc i
    rw [hi, coeff_natDegree, leadingCoeff_eq_zero] at hz
    rw [hz, natDegree_zero] at h
    omega
  have hdvd : ((X - C a) * (X - C b)) ^ 2 ∣ f := by
    rw [mul_pow]
    have hcop : IsCoprime (X - C a) (X - C b) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    exact hcop.pow.mul_dvd (sq_X_sub_C_dvd_of_eval_derivative ha ha')
      (sq_X_sub_C_dvd_of_eval_derivative hb hb')
  apply eq_zero_of_dvd_of_natDegree_lt hdvd
  simpa only [natDegree_pow, natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b),
    natDegree_X_sub_C] using hsmall

/-- Degree bound for the polynomial whose vanishing is the outer norm
equation. The index is chosen so that `q * (2 * d + 2) = 2 * n + 4`. -/
theorem natDegree_outer_norm_equation {q d n : ℕ} (hq : 2 < q)
    (hn : n = q - 2 + q * d) (a b u : k) {D P U B H : k[X]}
    (hD : D.natDegree = d) (hP : P.natDegree ≤ n + 2) (hU : U.natDegree ≤ n + 2)
    (hB : B.natDegree ≤ n - d) (hH : H.natDegree ≤ 2 * d + 2) :
    (P * U + C (u ^ q) * (((X - C a) * (X - C b) * D - 1) * B ^ 2) - H ^ q).natDegree ≤
      2 * n + 4 := by
  let J := (X - C a) * (X - C b)
  have hJ : J.natDegree ≤ 2 :=
    natDegree_mul_le_of_le (natDegree_X_sub_C_le a) (natDegree_X_sub_C_le b)
  have hJD : (J * D - 1).natDegree ≤ 2 + d := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le hJ hD.le) ?_)
    rw [natDegree_one]
    exact Nat.zero_le _
  have hdq : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega)
  have hmid : (C (u ^ q) * ((J * D - 1) * B ^ 2)).natDegree ≤ 2 * n + 4 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_mul_le_of_le hJD (natDegree_pow_le_of_le 2 hB)).trans (by omega)
  have hPU : (P * U).natDegree ≤ 2 * n + 4 :=
    (natDegree_mul_le_of_le hP hU).trans (by omega)
  have hHq : (H ^ q).natDegree ≤ 2 * n + 4 := by
    refine (natDegree_pow_le_of_le q hH).trans ?_
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    omega
  exact (natDegree_sub_le _ _).trans
    (max_le (natDegree_add_le_of_degree_le hPU hmid) hHq)

end SectionConjecture.Phase2.OuterNorm
