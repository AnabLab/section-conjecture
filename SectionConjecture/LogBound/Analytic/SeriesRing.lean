import Mathlib

/-!
# Sums and products of convergent power series

A power series over `ℂ`, in an arbitrary and possibly infinite set of variables, is *convergent*
if its coefficients grow at most geometrically in the total degree. This file proves step N1 in
H9 of issue #2098, as specified in issue #3227: convergent series are closed under products
(`IsConvergent.mul`) and sums (`IsConvergent.add`), and they contain the constants
(`isConvergent_C`) and the variables (`isConvergent_X`).

The estimate for products uses that a multi-index `n` is a sum of two multi-indices in at most
`2 ^ degree n` ways (`SeriesRing.card_antidiagonal_le`).
-/

set_option autoImplicit false

open MvPowerSeries

namespace SectionConjecture.LogBound.Analytic

variable {σ : Type*}

/-- A power series over `ℂ` is convergent if its coefficients grow at most geometrically in
the total degree. -/
def IsConvergent (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ C R : ℝ, 0 < R ∧ ∀ n : σ →₀ ℕ, ‖coeff n f‖ ≤ C * R ^ Finsupp.degree n

namespace SeriesRing

/-- A multi-index `n` is the sum of two multi-indices in at most `2 ^ degree n` ways. -/
theorem card_antidiagonal_le [DecidableEq σ] (n : σ →₀ ℕ) :
    (Finset.HasAntidiagonal.antidiagonal n).card ≤ 2 ^ Finsupp.degree n := by
  calc (Finset.HasAntidiagonal.antidiagonal n).card ≤ (Finset.Iic n).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq h => ?_
        · rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [Finset.mem_coe, Finset.mem_Iic, ← hp]
          exact le_self_add
        · rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
          rw [← hq, ← h] at hp
          exact Prod.ext h (add_left_cancel hp)
    _ = ∏ i ∈ n.support, (n i + 1) := by simp [Finsupp.card_Iic]
    _ ≤ ∏ i ∈ n.support, 2 ^ n i := Finset.prod_le_prod fun _ _ => Nat.lt_two_pow_self
    _ = 2 ^ Finsupp.degree n := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

/-- Two convergent series satisfy geometric bounds with nonnegative constants and a common
growth rate. -/
theorem exists_common_bound {f g : MvPowerSeries σ ℂ} (hf : IsConvergent f)
    (hg : IsConvergent g) :
    ∃ A B R : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < R ∧ (∀ n, ‖coeff n f‖ ≤ A * R ^ Finsupp.degree n) ∧
      ∀ n, ‖coeff n g‖ ≤ B * R ^ Finsupp.degree n := by
  obtain ⟨A, R, hR, hA⟩ := hf
  obtain ⟨B, S, hS, hB⟩ := hg
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0)
  refine ⟨A, B, max R S, hA0, hB0, lt_max_of_lt_left hR, fun n => (hA n).trans ?_,
    fun n => (hB n).trans ?_⟩
  · gcongr
    exact le_max_left R S
  · gcongr
    exact le_max_right R S

end SeriesRing

/-- The product of two convergent series is convergent. -/
theorem IsConvergent.mul {f g : MvPowerSeries σ ℂ} (hf : IsConvergent f) (hg : IsConvergent g) :
    IsConvergent (f * g) := by
  classical
  obtain ⟨A, B, R, hA, hB, hR, hf, hg⟩ := SeriesRing.exists_common_bound hf hg
  refine ⟨A * B, 2 * R, by positivity, fun n => ?_⟩
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖coeff p.1 f * coeff p.2 g‖ ≤ A * B * R ^ Finsupp.degree n := by
    intro p hp
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add, pow_add, norm_mul,
      mul_mul_mul_comm]
    exact mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity)
  have hcard : ((Finset.HasAntidiagonal.antidiagonal n).card : ℝ) ≤ 2 ^ Finsupp.degree n := by
    exact_mod_cast SeriesRing.card_antidiagonal_le n
  rw [coeff_mul]
  calc _ ≤ (Finset.HasAntidiagonal.antidiagonal n).card • (A * B * R ^ Finsupp.degree n) :=
        (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hterm)
    _ ≤ 2 ^ Finsupp.degree n * (A * B * R ^ Finsupp.degree n) := by
        rw [nsmul_eq_mul]
        gcongr
    _ = A * B * (2 * R) ^ Finsupp.degree n := by rw [mul_pow]; ring

/-- The sum of two convergent series is convergent. -/
theorem IsConvergent.add {f g : MvPowerSeries σ ℂ} (hf : IsConvergent f) (hg : IsConvergent g) :
    IsConvergent (f + g) := by
  obtain ⟨A, B, R, -, -, hR, hf, hg⟩ := SeriesRing.exists_common_bound hf hg
  refine ⟨A + B, R, hR, fun n => ?_⟩
  rw [map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf n) (hg n))

/-- A constant series is convergent. -/
theorem isConvergent_C (c : ℂ) : IsConvergent (C c : MvPowerSeries σ ℂ) := by
  classical
  refine ⟨‖c‖, 1, one_pos, fun n => ?_⟩
  rw [coeff_C, one_pow, mul_one]
  split_ifs <;> simp

/-- A variable is a convergent series. -/
theorem isConvergent_X (i : σ) : IsConvergent (X i : MvPowerSeries σ ℂ) := by
  classical
  refine ⟨1, 1, one_pos, fun n => ?_⟩
  rw [coeff_X, one_pow, mul_one]
  split_ifs <;> simp

end SectionConjecture.LogBound.Analytic
