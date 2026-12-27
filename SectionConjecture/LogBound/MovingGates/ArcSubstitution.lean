import SectionConjecture.LogBound.MovingGates.GroundSeries
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic

/-!
# Substitute the chosen arc into a polynomial

Trperiod 856–920. The total degree of a monomial affects only
the offset in the complex estimate. Its logarithmic denominator
depends on the weighted degree, counting just the Lie entries.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds PolyAction Real Finset

variable {S : Type} [Fintype S] {p : Nat.Primes} {B L : ℝ} {w : S → ℕ}
  {x : S → PowerSeries qbar}

/-- Count every occurrence of a variable as a separate factor. -/
theorem factors (x : S → PowerSeries qbar) (d : S →₀ ℕ) :
    monoEval d x = ∏ j : Σ i, Fin (d i), x j.1 := by
  rw [monoEval_prod, Fintype.prod_sigma]
  simp

/-- The number of Lie factors, counted with multiplicity. -/
theorem Clears.monomial (hx : ∀ i, Clears p (w i) (x i)) (d : S →₀ ℕ) :
    Clears p (Finsupp.weight w d) (monoEval d x) := by
  have h : Finsupp.weight w d = ∑ j : Σ i, Fin (d i), w j.1 := by
    rw [Finsupp.weight_eq_sum, Fintype.sum_sigma]
    simp
  rw [factors, h]
  exact Clears.prod (ι := Σ i, Fin (d i)) (s := univ) (x := fun j => x j.1)
    (d := fun j => w j.1) (fun j _ => hx j.1)

/-- Use the total degree in the offset and keep the growth slope uniform. -/
theorem Arch.monomial (hB : 0 ≤ B) (hx : ∀ i, Arch B L (x i)) (d : S →₀ ℕ) :
    Arch (d.degree * (1 + B)) (L + 1) (monoEval d x) := by
  have h : d.degree = Fintype.card (Σ i, Fin (d i)) := by
    rw [Finsupp.degree_eq_sum, Fintype.card_sigma]
    simp
  rw [factors, h]
  exact Arch.prod hB (fun j => hx j.1)

/-- Integral coefficients contribute no logarithms. -/
theorem Clears.constant {c : qbar} (hc : IsIntegral ℤ c) : Clears p 0 (PowerSeries.C c) := by
  apply Clears.of_integral
  intro i
  rw [PowerSeries.coeff_C]
  split
  · exact hc
  · exact isIntegral_zero

open MvPolynomial

variable {P : MvPolynomial S qbar} {M N : ℕ} {U : ℝ}

/-- Use the sum of absolute values of the coefficients once. In particular
there is no factor depending on the number of variables in the slope. -/
theorem Arch.equation (hB : 0 ≤ B) (hx : ∀ i, Arch B L (x i)) (hd : P.totalDegree ≤ N)
    (hP : ∀ v : Emb qbar, v.base = none → ∑ d ∈ P.support, v.abv (P.coeff d) ≤ exp U) :
    Arch (U + N * (1 + B)) (L + 1) (eval₂ PowerSeries.C x P) := by
  intro v hv i
  rw [eval₂_eq, map_sum]
  simp_rw [PowerSeries.coeff_C_mul]
  let b := N * (1 + B) + (L + 1) * i
  have h (d : S →₀ ℕ) (h : d ∈ P.support) :
      v.abv (PowerSeries.coeff i (monoEval d x)) ≤ exp b := by
    refine (Arch.monomial hB hx d v hv i).trans (exp_le_exp.mpr ?_)
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((degree_le_totalDegree h).trans hd)) (by positivity)) _
  rw [add_assoc, exp_add]
  refine (v.abv.sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (hP v hv) (exp_pos b).le))
  rw [sum_mul]
  refine sum_le_sum fun d hmem => ?_
  rw [v.abv.map_mul]
  exact mul_le_mul_of_nonneg_left (h d hmem) (v.abv.nonneg _)

/-- An integral polynomial only charges the maximal weight of a monomial. -/
theorem Clears.equation (hx : ∀ i, Clears p (w i) (x i))
    (hw : ∀ d ∈ P.support, Finsupp.weight w d ≤ M)
    (hc : ∀ d, IsIntegral ℤ (P.coeff d)) :
    Clears p M (eval₂ PowerSeries.C x P) := by
  rw [eval₂_eq]
  refine Clears.sum fun d hd => ?_
  exact ((Clears.constant (hc d)).mul (Clears.monomial hx d)).mono
    (by simpa using hw d hd)

/-- A fixed denominator for point variables can be charged once per occurrence. -/
theorem Clears.scaled {a : qbar}
    (hx : ∀ i, Clears p (w i) (PowerSeries.C a * x i)) (d : S →₀ ℕ) :
    Clears p (Finsupp.weight w d) (PowerSeries.C (a ^ d.degree) * monoEval d x) := by
  have h : monoEval d (fun _ : S => PowerSeries.C a) = PowerSeries.C (a ^ d.degree) := by
    rw [monoEval_prod, Finsupp.degree_eq_sum, map_pow, Finset.prod_pow_eq_pow_sum]
  rw [← h, ← monoEval_mul]
  exact Clears.monomial hx d

/-- The common clearing power on an equation pays for all the fixed
point denominators. The unused powers in each summand are integral. -/
theorem Clears.scaled_equation {a : qbar} (ha : IsIntegral ℤ a)
    (hx : ∀ i, Clears p (w i) (PowerSeries.C a * x i)) (hd : P.totalDegree ≤ N)
    (hw : ∀ d ∈ P.support, Finsupp.weight w d ≤ M)
    (hc : ∀ d, IsIntegral ℤ (P.coeff d)) :
    Clears p M (PowerSeries.C (a ^ N) * eval₂ PowerSeries.C x P) := by
  rw [eval₂_eq, mul_sum]
  refine Clears.sum fun d hmem => ?_
  have h := (degree_le_totalDegree hmem).trans hd
  have hpow : a ^ N = a ^ (N - d.degree) * a ^ d.degree := by
    rw [← pow_add, Nat.sub_add_cancel h]
  change Clears p M (PowerSeries.C (a ^ N) * (PowerSeries.C (P.coeff d) * monoEval d x))
  rw [hpow, map_mul, mul_mul_mul_comm, ← map_mul]
  exact ((Clears.constant ((ha.pow _).mul (hc d))).mul (Clears.scaled hx d)).mono
    (by simpa using hw d hmem)

end
end SectionConjecture.LogBound.MovingGates.Radial
