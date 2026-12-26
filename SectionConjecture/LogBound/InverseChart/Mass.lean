import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Truncated absolute sums on a polydisk

Trperiod 779–795. Weight each coefficient by the radius to its
total degree. The sum of these weights will stay bounded uniformly
in the truncation when the radius is sufficiently small.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open Finset MvPowerSeries

variable {k J ι : Type} [Field k] [Finite J] (v : AbsoluteValue k ℝ) (r : ℝ)

/-- All multi-indices through degree n. -/
def indices (J : Type) [Finite J] (n : ℕ) := (Finsupp.finite_of_degree_le (σ := J) n).toFinset

@[simp] theorem mem_indices {n : ℕ} {d : J →₀ ℕ} : d ∈ indices J n ↔ d.degree ≤ n := by
  simp [indices]

/-- Absolute sum on the closed polydisk, truncated after degree n. -/
def mass (n : ℕ) (f : MvPowerSeries J k) : ℝ :=
  ∑ d ∈ indices J n, v (coeff d f) * r ^ d.degree

variable {r} {n : ℕ} {f g : MvPowerSeries J k}

theorem mass_nonneg (hr : 0 ≤ r) (n : ℕ) (f : MvPowerSeries J k) : 0 ≤ mass v r n f :=
  sum_nonneg fun _ _ => mul_nonneg (v.nonneg _) (by positivity)

theorem term_le (hr : 0 ≤ r) (f : MvPowerSeries J k) (d : J →₀ ℕ) :
    v (coeff d f) * r ^ d.degree ≤ mass v r d.degree f :=
  single_le_sum (f := fun d => v (coeff d f) * r ^ d.degree)
    (fun _ _ => mul_nonneg (v.nonneg _) (by positivity)) (mem_indices.mpr le_rfl)

theorem mass_zero {f : MvPowerSeries J k} (hf : constantCoeff f = 0) : mass v r 0 f = 0 := by
  refine sum_eq_zero fun d hd => ?_
  have h := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero (mem_indices.mp hd))
  simp [h, hf]

theorem mass_add (hr : 0 ≤ r) (n : ℕ) (f g : MvPowerSeries J k) :
    mass v r n (f + g) ≤ mass v r n f + mass v r n g := by
  rw [mass, mass, mass, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (v.add_le _ _) (by positivity)

theorem mass_sum (hr : 0 ≤ r) (n : ℕ) (s : Finset ι) (f : ι → MvPowerSeries J k) :
    mass v r n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass v r n (f i) := by
  simp only [mass, map_sum]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (v.sum_le ..) (by positivity)

theorem mass_smul (a : k) (n : ℕ) (f : MvPowerSeries J k) :
    mass v r n (a • f) = v a * mass v r n f := by
  simp only [mass, coeff_smul, map_mul, mul_sum, mul_assoc]

theorem mass_X (hr : 0 ≤ r) (n : ℕ) (j : J) : mass v r n (X j) ≤ r := by
  classical
  by_cases hn : n = 0
  · rw [hn, mass_zero v (constantCoeff_X j)]; exact hr
  rw [mass, sum_eq_single (Finsupp.single j 1)]
  · simp [coeff_X]
  · intro d _ hd
    simp [coeff_X, hd]
  · intro h
    exact False.elim (h (mem_indices.mpr (by rw [Finsupp.degree_single]; omega)))

end
end SectionConjecture.LogBound.InverseChart
