import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The polynomial for two coalescing endpoint values

Lemma 18.1 and addendum Proposition 31. We use two integral variables for
the interpolation polynomial. For the sharp order of vanishing we use
iterated power series, first in u and then in x = w₀ − 1.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

/-- Equation (18.1) (`eq:switch`), in the two variables w₀ and u. -/
def switchPoly (R : ℕ) : MvPolynomial (Fin 2) ℤ :=
  let w : MvPolynomial (Fin 2) ℤ := MvPolynomial.X (0 : Fin 2)
  let u : MvPolynomial (Fin 2) ℤ := MvPolynomial.X (1 : Fin 2)
  (1 - (1 - w) ^ R) * (w - 1 + u) ^ R *
    ∑ j ∈ Finset.range R, MvPolynomial.C ((R + j - 1).choose j : ℤ) *
      (1 - w) ^ j * u ^ (R - 1 - j)

open MvPolynomial in
/-- Lemma 18.1 (`lem:switch`), addendum Proposition 31(i).
The initial zero and the order R zero along the moving endpoint. -/
theorem switch_degree_and_dvd {R : ℕ} (hR : 1 ≤ R) :
    (switchPoly R).totalDegree ≤ 3 * R - 1 ∧
    X 0 * (X 0 - 1 + X 1) ^ R ∣ switchPoly R := by
  have hpow (n : ℕ) (p : MvPolynomial (Fin 2) ℤ) (hp : p.totalDegree ≤ 1) :
      (p ^ n).totalDegree ≤ n :=
    (totalDegree_pow p n).trans <| (Nat.mul_le_mul_left n hp).trans_eq (mul_one n)
  have hw : (1 - X 0 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have hu : (X 0 - 1 + X 1 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans <| max_le ((totalDegree_sub _ _).trans (by simp)) (by simp)
  unfold switchPoly
  constructor
  · rw [show 3 * R - 1 = R + R + (R - 1) by omega]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hpow R _ hu))
      exact (totalDegree_sub _ _).trans (max_le (by simp) (hpow R _ hw))
    · apply totalDegree_finsetSum_le
      intro j hj
      have hj' := Finset.mem_range.mp hj
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow]
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (Nat.add_le_add_right (hpow j _ hw) _).trans (by omega)
  · apply dvd_mul_of_dvd_left
    apply mul_dvd_mul _ (dvd_refl _)
    have hd := one_sub_dvd_one_sub_pow (1 - X 0 : MvPolynomial (Fin 2) ℤ) R
    rw [sub_sub_cancel] at hd
    exact hd

section

variable {A : Type*} [CommRing A] (x u : A)

/-- The sum in (18.1) with independent truncation degree `n`. -/
private def switchSum (R n : ℕ) : A :=
  ∑ j ∈ Finset.range (n + 1), (Nat.multichoose R j : A) * (-x) ^ j * u ^ (n - j)

private lemma switchSum_succ (R n : ℕ) :
    switchSum x u R (n + 1) =
      u * switchSum x u R n + Nat.multichoose R (n + 1) * (-x) ^ (n + 1) := by
  unfold switchSum
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [show n + 1 - j = n - j + 1 by omega, pow_succ]
  ring

/-- Pascal's identity cancels adjacent terms except for the last power of `-x`. -/
private lemma mul_switchSum_succ (R n : ℕ) :
    (x + u) * switchSum x u (R + 1) n =
      u * switchSum x u R n - Nat.multichoose (R + 1) n * (-x) ^ (n + 1) := by
  induction n with
  | zero => simp [switchSum, add_comm]
  | succ n ih =>
    rw [switchSum_succ, switchSum_succ x u R, mul_add, mul_left_comm (x + u) u, ih,
      Nat.multichoose_succ_succ, Nat.cast_add]
    ring

/-- The truncated inverse identity of Proposition 31(ii), without inverting `u`. -/
private lemma switchSum_congr (R n : ℕ) :
    x ^ (n + 1) ∣ (x + u) ^ R * switchSum x u R n - u ^ (R + n) := by
  induction R with
  | zero =>
    have h : switchSum x u 0 n = u ^ n := by
      simp [switchSum, Finset.sum_range_succ']
    simp [h]
  | succ R ih =>
    rw [pow_succ (x + u), mul_assoc, mul_switchSum_succ, Nat.succ_add, pow_succ' u,
      mul_sub, mul_left_comm _ u, sub_right_comm, ← mul_sub]
    have hneg : x ^ (n + 1) ∣ (-x) ^ (n + 1) :=
      pow_dvd_pow_of_dvd (dvd_neg.mpr (dvd_refl x)) _
    exact dvd_sub (ih.mul_left u) ((hneg.mul_left _).mul_left _)

private lemma switchSum_congr_self {R : ℕ} (hR : 1 ≤ R) :
    x ^ R ∣ (x + u) ^ R * switchSum x u R (R - 1) - u ^ (2 * R - 1) := by
  have h := switchSum_congr x u R (R - 1)
  rw [Nat.sub_add_cancel hR, show R + (R - 1) = 2 * R - 1 by omega] at h
  exact h

end

open MvPolynomial in
/-- Lemma 18.1 (`lem:switch`), addendum Proposition 31(ii).
Integral congruence at the final endpoint, including the locus u = 0. -/
theorem switch_congr {R : ℕ} (hR : 1 ≤ R) :
    (X 0 - 1) ^ R ∣ switchPoly R - X 1 ^ (2 * R - 1) := by
  dsimp only [switchPoly]
  rw [mul_assoc, sub_mul, one_mul, sub_right_comm]
  apply dvd_sub
  · have h := switchSum_congr_self (X 0 - 1 : MvPolynomial (Fin 2) ℤ) (X 1) hR
    rw [switchSum, Nat.sub_add_cancel hR, neg_sub] at h
    have hC (k : ℕ) : (C (k : ℤ) : MvPolynomial (Fin 2) ℤ) = k := map_natCast C k
    simp only [hC, ← Nat.multichoose_eq]
    exact h
  · apply dvd_mul_of_dvd_left
    apply pow_dvd_pow_of_dvd
    rw [← neg_sub (X 0) 1, dvd_neg]

open PowerSeries in
/-- Only the last summand contributes to the top coefficient in Proposition 31(iii). -/
private lemma coeff_switchSum {A : Type*} [CommRing A] (u : A) (R n : ℕ) :
    coeff n (switchSum X (C u) R n) = (Nat.multichoose R n : A) * (-1) ^ n := by
  have hX : -(X : PowerSeries A) = C (-1 : A) * X := by simp
  simp only [switchSum, map_sum, hX, mul_pow, ← map_pow, coeff_mul_C, coeff_natCast_mul,
    coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

open PowerSeries in
/-- Lemma 18.1 (`lem:switch`), addendum Proposition 31(iii).
In F⟦u⟧⟦x⟧ the intersection of the two-generator ideal with the coefficient
ring F⟦u⟧ is exactly the multiples of u^(2R−1). -/
theorem switch_intersection {F : Type*} [Field F] [CharZero F] {R : ℕ} (hR : 1 ≤ R)
    (a : PowerSeries F) :
    (∃ G H : PowerSeries (PowerSeries F),
      C a = (X + C X) ^ R * G + X ^ R * H) ↔ X ^ (2 * R - 1) ∣ a := by
  let S := switchSum (X : PowerSeries (PowerSeries F)) (C X) R (R - 1)
  have hd : X ^ R ∣ (X + C X) ^ R * S - C ((X : PowerSeries F) ^ (2 * R - 1)) := by
    rw [map_pow]
    exact switchSum_congr_self X (C X) hR
  obtain ⟨T, hT⟩ := hd
  rw [sub_eq_iff_eq_add] at hT
  constructor
  · rintro ⟨G, H, ha⟩
    -- Multiply by S to recover the multiple of u^(2R−1) modulo x^R.
    have h : X ^ R ∣ C a * S - C (X ^ (2 * R - 1)) * G := by
      refine ⟨T * G + H * S, ?_⟩
      rw [ha, add_mul, mul_right_comm _ G, hT]
      ring
    -- In degree R−1 the factor multiplying a is a unit in F⟦u⟧.
    have hc := X_pow_dvd_iff.mp h (R - 1) (by omega)
    rw [map_sub, coeff_C_mul, coeff_C_mul, sub_eq_zero] at hc
    have hu : IsUnit (coeff (R - 1) S) := by
      dsimp only [S]
      rw [coeff_switchSum, Nat.multichoose_eq]
      refine IsUnit.mul ?_ (isUnit_neg_one.pow _)
      rw [← map_natCast (C : F →+* PowerSeries F)]
      exact IsUnit.map _ (isUnit_iff_ne_zero.mpr
        (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))))
    exact hu.dvd_mul_right.mp ⟨_, hc⟩
  · rintro ⟨b, rfl⟩
    refine ⟨S * C b, -(T * C b), ?_⟩
    rw [map_mul, ← mul_assoc, hT]
    ring

end

end SectionConjecture.LogBound.Coding
