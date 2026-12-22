import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Rat.Cast.Defs

/-!
# Constant jets with a long denominator

Sections 18.2–18.3 and addendum Lemma 5. The coefficient m/D is encoded
by an integral polynomial vanishing at zero whose jet at 1/D is constant.
-/

open Polynomial

namespace SectionConjecture.LogBound.Coding

noncomputable section

/-- The expansion of E in addendum Lemma 5, indexed by j starting at zero. -/
def encode (m : ℤ) (D R : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range R,
    C (m * (-1) ^ j * (R.choose (j + 1) : ℤ) * (D : ℤ) ^ j) * X ^ (j + 1)

/-- §§18.2–18.3 (the coordinate c = 1/D), addendum Lemma 5
(`lem:encode`). The cost of encoding one coefficient, including its degree
and the estimate used to choose the digit lengths. -/
theorem encode_bounds (m : ℤ) {D R : ℕ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    (encode m D R).coeff 0 = 0 ∧ (encode m D R).natDegree ≤ R ∧
    ∀ i, |(encode m D R).coeff i| ≤ |m| * 2 ^ R * (D : ℤ) ^ (R - 1) := by
  have hzero : (encode m D R).coeff 0 = 0 := by simp [encode]
  refine ⟨hzero, ?_, ?_⟩
  · unfold encode
    refine natDegree_le_of_degree_le ((degree_sum_le _ _).trans (Finset.sup_le ?_))
    intro j hj
    exact (degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr (Finset.mem_range.mp hj))
  · have hbase : 0 ≤ |m| * 2 ^ R :=
      mul_nonneg (abs_nonneg _) (pow_nonneg (by decide) _)
    have hnonneg := mul_nonneg hbase (pow_nonneg (Int.natCast_nonneg D) (R - 1))
    rintro (_ | j)
    · rwa [hzero, abs_zero]
    -- Only the term indexed by j contributes to the coefficient of X^(j+1).
    simp only [encode, finsetSum_coeff, coeff_C_mul_X_pow, Nat.succ.injEq,
      Finset.sum_ite_eq, Finset.mem_range]
    split
    next hj =>
      have hj' : j ≤ R - 1 := (Nat.le_sub_iff_add_le hR).mpr hj
      simp [abs_mul, abs_pow]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow R (j + 1))
          (abs_nonneg _))
        (pow_le_pow_right₀ (by exact_mod_cast hD) hj')
        (pow_nonneg (Int.natCast_nonneg _) _) hbase
    next => rwa [abs_zero]

/-- §§18.2–18.3, addendum Lemma 5 (`lem:encode`). Over the
rationals the polynomial agrees to order R with the constant m/D at 1/D. -/
theorem encode_jet (m : ℤ) {D R : ℕ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    let e := (encode m D R).map (Int.castRingHom ℚ)
    e = C ((m : ℚ) / D) * (1 - (1 - C (D : ℚ) * X) ^ R) ∧
      (X - C ((D : ℚ)⁻¹)) ^ R ∣ e - C ((m : ℚ) / D) := by
  intro e
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
  have hscale : C ((m : ℚ) / D) * C (D : ℚ) = C (m : ℚ) := by
    rw [← map_mul, div_mul_cancel₀ _ hD']
  have he : e = C ((m : ℚ) / D) * (1 - (1 - C (D : ℚ) * X) ^ R) := by
    unfold e encode
    -- Split off the constant term of the binomial expansion.
    rw [Polynomial.map_sum, sub_eq_add_neg 1 (C (D : ℚ) * X), add_comm (1 : ℚ[X]),
      add_pow, Finset.sum_range_succ']
    simp only [one_pow, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      sub_add_cancel_right]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [Int.coe_castRingHom, ← hscale, C_eq_natCast, neg_pow ((D : ℚ[X]) * X),
      mul_pow (D : ℚ[X]) X]
    ring
  refine ⟨he, ?_⟩
  have hfactor : 1 - C (D : ℚ) * X = -C (D : ℚ) * (X - C ((D : ℚ)⁻¹)) := by
    rw [neg_mul, mul_sub, ← map_mul, mul_inv_cancel₀ hD', map_one, neg_sub]
  refine ⟨C (m : ℚ) * (-C (D : ℚ)) ^ (R - 1), ?_⟩
  rw [he, hfactor, mul_pow, ← pow_mul_pow_sub (-C (D : ℚ)) hR, pow_one, ← hscale]
  ring

end

end SectionConjecture.LogBound.Coding
