import OAI.NumberTheory.TwoPoint.ShortIntervals.MRTCharacterContinuation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An elementary bound for Dirichlet `L`-functions at `1`

For a nontrivial Dirichlet character `χ` modulo `q`, partial summation writes
`L(s, χ) = s ∫_1^∞ S(t) t^{-s-1} dt` with `S(t) = ∑_{n ≤ t} χ(n)`, throughout `Re s > 0`.
openai/math proves this (`OAI.TwoPointCorrelations.mrtCharacterAbelIntegral_eq_LFunction_of_pos`),
with the consequence `‖L(s, χ)‖ ≤ q ‖s‖ / Re s`
(`OAI.TwoPointCorrelations.mrt_character_LFunction_norm_le`). Since `‖S(t)‖ ≤ min(t, q)`,
splitting the integral at `q` gives `‖L(1, χ)‖ ≤ 1 + log q`.
-/

open Finset Filter MeasureTheory
open OAI.TwoPointCorrelations

namespace SectionConjecture.Standard.CyclotomicClassNumber

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- The trivial bound `‖S(t)‖ ≤ t` for the summatory function of a Dirichlet character. -/
lemma norm_mrtCharacterSummatory_le_self (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : 0 ≤ t) :
    ‖mrtCharacterSummatory χ t‖ ≤ t := by
  calc ‖mrtCharacterSummatory χ t‖ ≤ ∑ n ∈ Icc 1 ⌊t⌋₊, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 ⌊t⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = (⌊t⌋₊ : ℝ) := by simp
    _ ≤ t := Nat.floor_le ht

/-- `‖L(1, χ)‖ ≤ 1 + log q` for a nontrivial Dirichlet character `χ` modulo `q`. -/
theorem norm_LFunction_one_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 1 + Real.log q := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  rw [← mrtCharacterAbelIntegral_eq_LFunction_of_pos χ hχ (by norm_num), mrtCharacterAbelIntegral,
    one_mul]
  have hint := mrtCharacterAbelKernel_integrable χ hχ (s := 1) (by norm_num)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hq1, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
    (hint.mono_set (Set.Ioi_subset_Ioi hq1))]
  refine (norm_add_le _ _).trans (add_comm (1 : ℝ) _ ▸ add_le_add ?_ ?_)
  · have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 (q : ℝ)) := by
      have : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 (q : ℝ)) :=
        continuousOn_inv₀.mono (fun t ht => (zero_lt_one.trans_le ht.1).ne')
      exact (this.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc _ ≤ ∫ t in Set.Ioc 1 (q : ℝ), t⁻¹ := by
          apply norm_integral_le_of_norm_le hinv
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht.1
          rw [mrtCharacterAbelKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          norm_num
          calc ‖mrtCharacterSummatory χ t‖ * (t ^ 2)⁻¹ ≤ t * (t ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (norm_mrtCharacterSummatory_le_self χ ht0.le)
                  (by positivity)
            _ = t⁻¹ := by field_simp
      _ = Real.log q := by
          rw [← intervalIntegral.integral_of_le hq1, integral_inv_of_pos zero_lt_one
            (zero_lt_one.trans_le hq1), div_one]
  · have hexp : (-2 : ℝ) < -1 := by norm_num
    have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
    calc _ ≤ ∫ t in Set.Ioi (q : ℝ), (q : ℝ) * t ^ (-2 : ℝ) := by
          apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hexp hq0).const_mul _)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have := mrtCharacterAbelKernel_norm_le χ hχ 1 (hq1.trans_lt ht)
          norm_num at this ⊢
          exact this
      _ = 1 := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hq0]
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
          field_simp

end SectionConjecture.Standard.CyclotomicClassNumber
