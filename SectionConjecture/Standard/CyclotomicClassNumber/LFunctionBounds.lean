/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology

/-!
# Elementary bounds for Dirichlet `L`-functions

For a nontrivial Dirichlet character `χ` modulo `q`, partial summation writes
`L(s, χ) = s ∫_1^∞ S(t) t^{-s-1} dt` with `S(t) = ∑_{n ≤ t} χ(n)`, `‖S(t)‖ ≤ min(t, q)`,
throughout `Re s > 0`. This gives

* `‖L(s, χ)‖ ≤ q ‖s‖ / Re s` for `Re s > 0`;
* `‖L(1, χ)‖ ≤ 1 + log q`.

The first part (the Abel integral and its continuation to `Re s > 0`) is ported from
openai/math, `OAI/NumberTheory/TwoPoint/ShortIntervals/MRTCharacter{Sums,Abel,Continuation}.lean`.
-/

open Finset Filter MeasureTheory Asymptotics
open scoped Topology

namespace SectionConjecture.Standard.CyclotomicClassNumber

section Sums

variable {q : ℕ}

lemma character_shift (χ : DirichletCharacter ℂ q) (k n : ℕ) :
    χ ((q * k + n : ℕ) : ZMod q) = χ (n : ZMod q) := by
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

variable [NeZero q]

lemma character_period_sum (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ n ∈ range q, χ (n : ZMod q)) = 0 := by
  have hs := χ.sum_eq_zero_of_ne_one hχ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    calc
      _ = ∑ n : Fin (q + 1), χ (n.val : ZMod (q + 1)) :=
        (Fin.sum_univ_eq_sum_range (fun n : ℕ => χ (n : ZMod (q + 1))) (q + 1)).symm
      _ = ∑ n : ZMod (q + 1), χ n := by
        apply sum_congr rfl
        intro n _
        exact congrArg χ (ZMod.natCast_zmod_val (n := q + 1) n)
      _ = 0 := hs

lemma character_full_periods (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (k : ℕ) :
    (∑ n ∈ range (q * k), χ (n : ZMod q)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    simp_rw [character_shift]
    exact character_period_sum χ hχ

lemma character_prefix_remainder (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    (∑ n ∈ range N, χ (n : ZMod q)) = ∑ n ∈ range (N % q), χ (n : ZMod q) := by
  have hN : N = q * (N / q) + N % q := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm
  conv_lhs => rw [hN, sum_range_add, character_full_periods χ hχ, zero_add]
  exact sum_congr rfl (fun n _ => character_shift χ (N / q) n)

lemma character_prefix_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
  rw [character_prefix_remainder χ hχ]
  calc
    _ ≤ ∑ n ∈ range (N % q), ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range (N % q), (1 : ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = (N % q : ℕ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt N (NeZero.pos q)).le

lemma character_Icc_eq (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    (∑ n ∈ Icc 1 N, χ (n : ZMod q)) = ∑ n ∈ range (N + 1), χ (n : ZMod q) := by
  have hq : q ≠ 1 := by
    intro hq
    subst q
    apply hχ
    ext n
    have hn : n = (1 : ZMod 1) := Subsingleton.elim _ _
    simp [hn]
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  rw [Nat.range_succ_eq_Icc_zero]
  have hset : Icc 1 N = Ioc 0 N := by ext n; simp; omega
  rw [hset, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), Nat.cast_zero,
    MulChar.map_zero χ, zero_add]

/-- Partial sums of a nontrivial Dirichlet character modulo `q` are bounded by `q`. -/
lemma character_Icc_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
  rw [character_Icc_eq χ hχ]
  exact character_prefix_norm χ hχ (N + 1)

lemma character_sum_bigO (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, χ (n : ZMod q)) =O[atTop] (fun N : ℕ => (N : ℝ) ^ (0 : ℝ)) := by
  refine isBigO_iff.mpr ⟨(q : ℝ), Eventually.of_forall (fun N => ?_)⟩
  simpa only [Real.rpow_zero, norm_one, mul_one] using character_Icc_norm χ hχ N

lemma LFunction_eq_abel (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Set.Ioi (1 : ℝ), (∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact LSeries_eq_mul_integral (fun n => χ (n : ZMod q)) (by norm_num : (0 : ℝ) ≤ 0)
    (by linarith : (0 : ℝ) < s.re) (χ.LSeriesSummable_of_one_lt_re hs)
    (character_sum_bigO χ hχ)

end Sums

section Abel

variable {q : ℕ}

/-- The summatory function `S(t) = ∑_{1 ≤ n ≤ t} χ(n)`. -/
noncomputable def characterSummatory (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod q)

/-- The integrand `S(t) t^{-s-1}` of the Abel integral. -/
noncomputable def characterAbelKernel (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  characterSummatory χ t * (t : ℂ) ^ (-(s + 1))

/-- The Abel integral `s ∫_1^∞ S(t) t^{-s-1} dt`. -/
noncomputable def characterAbelIntegral (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), characterAbelKernel χ s t

lemma characterSummatory_measurable (χ : DirichletCharacter ℂ q) :
    Measurable (characterSummatory χ) :=
  (measurable_from_nat (f := fun N => ∑ n ∈ Icc 1 N, χ (n : ZMod q))).comp Nat.measurable_floor

lemma characterSummatory_norm_le_self (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : 0 ≤ t) :
    ‖characterSummatory χ t‖ ≤ t := by
  calc ‖characterSummatory χ t‖ ≤ ∑ n ∈ Icc 1 ⌊t⌋₊, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 ⌊t⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = (⌊t⌋₊ : ℝ) := by simp
    _ ≤ t := Nat.floor_le ht

lemma characterAbelKernel_measurable (χ : DirichletCharacter ℂ q) (s : ℂ) :
    AEStronglyMeasurable (characterAbelKernel χ s) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
  exact (characterSummatory_measurable χ).aestronglyMeasurable.mul
    (hpow.aestronglyMeasurable measurableSet_Ioi)

variable [NeZero q]

lemma characterSummatory_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖characterSummatory χ t‖ ≤ (q : ℝ) :=
  character_Icc_norm χ hχ ⌊t⌋₊

lemma characterAbelKernel_norm_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖characterAbelKernel χ s t‖ ≤ (q : ℝ) * t ^ (-(s.re + 1)) := by
  rw [characterAbelKernel, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
    Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (characterSummatory_norm χ hχ t)
    (Real.rpow_nonneg (zero_lt_one.trans ht).le _)

lemma characterAbelKernel_integrable (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (characterAbelKernel χ s) (Set.Ioi (1 : ℝ)) := by
  have hmajor : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one).const_mul (q : ℝ)
  refine hmajor.mono' (characterAbelKernel_measurable χ s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact characterAbelKernel_norm_le χ hχ s ht

lemma characterAbelKernel_integral_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1 : ℝ), characterAbelKernel χ s t‖ ≤ (q : ℝ) / s.re := by
  have hexp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (q : ℝ))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact characterAbelKernel_norm_le χ hχ s ht
    _ = (q : ℝ) / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
      field_simp [ne_of_gt hs]
      ring

lemma characterAbelIntegral_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖characterAbelIntegral χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [characterAbelIntegral, norm_mul]
  calc
    _ ≤ ‖s‖ * ((q : ℝ) / s.re) :=
      mul_le_mul_of_nonneg_left (characterAbelKernel_integral_norm χ hχ hs) (norm_nonneg s)
    _ = _ := by ring

lemma characterAbelIntegral_eq_LFunction (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    characterAbelIntegral χ s = DirichletCharacter.LFunction χ s :=
  (LFunction_eq_abel χ hχ hs).symm

end Abel

section Continuation

variable {q : ℕ}

/-- The summatory function cut off below `1`, as input of a Mellin transform. -/
noncomputable def characterAbelInput (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (characterSummatory χ)

lemma characterAbelInput_measurable (χ : DirichletCharacter ℂ q) :
    Measurable (characterAbelInput χ) :=
  (characterSummatory_measurable χ).indicator measurableSet_Ioi

lemma characterAbelInput_bigO_zero (χ : DirichletCharacter ℂ q) (b : ℝ) :
    characterAbelInput χ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  have hnot : t ∉ Set.Ioi (1 : ℝ) := by change ¬1 < t; linarith
  simp only [characterAbelInput, Set.indicator_of_notMem hnot, norm_zero, zero_mul, le_refl]

lemma characterAbelIntegral_eq_mellin (χ : DirichletCharacter ℂ q) (s : ℂ) :
    characterAbelIntegral χ s = s * mellin (characterAbelInput χ) (-s) := by
  unfold characterAbelIntegral mellin
  congr 1
  have heq : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • characterAbelInput χ t) =
      (Set.Ioi (1 : ℝ)).indicator (characterAbelKernel χ s) := by
    funext t
    by_cases ht : 1 < t
    · simp only [characterAbelInput, Set.indicator_apply, Set.mem_Ioi, ite_eq_left ht,
        smul_eq_mul, characterAbelKernel]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · have hn : t ∉ Set.Ioi (1 : ℝ) := ht
      simp only [characterAbelInput, Set.indicator_of_notMem hn, smul_zero]
  rw [heq, setIntegral_indicator measurableSet_Ioi]
  rw [Set.inter_eq_right.mpr (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) from
    fun t ht => lt_trans (show (0 : ℝ) < 1 from zero_lt_one) ht)]

variable [NeZero q]

lemma characterAbelInput_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖characterAbelInput χ t‖ ≤ (q : ℝ) := by
  by_cases ht : 1 < t
  · simpa only [characterAbelInput, Set.mem_Ioi, Set.indicator_apply, ite_eq_left ht] using
      characterSummatory_norm χ hχ t
  · simp only [characterAbelInput, Set.mem_Ioi, Set.indicator_apply, ite_eq_right ht, norm_zero]
    exact Nat.cast_nonneg q

lemma characterAbelInput_locallyIntegrable (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    LocallyIntegrableOn (characterAbelInput χ) (Set.Ioi (0 : ℝ)) := by
  refine (locallyIntegrableOn_const (s := Set.Ioi (0 : ℝ)) (q : ℝ)).mono
    (characterAbelInput_measurable χ).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using characterAbelInput_norm χ hχ t

lemma characterAbelInput_bigO_atTop (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    characterAbelInput χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound (q : ℝ) (Eventually.of_forall fun t => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using characterAbelInput_norm χ hχ t

lemma characterAbelIntegral_differentiableAt (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (characterAbelIntegral χ) s := by
  have hm : DifferentiableAt ℂ (mellin (characterAbelInput χ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      (characterAbelInput_locallyIntegrable χ hχ) (characterAbelInput_bigO_atTop χ hχ)
      (b := -s.re - 1)
    · simpa only [Complex.neg_re] using neg_neg_of_pos hs
    · exact characterAbelInput_bigO_zero χ _
    · simp only [Complex.neg_re]
      linarith
  have heq : characterAbelIntegral χ = fun z => z * mellin (characterAbelInput χ) (-z) :=
    funext (characterAbelIntegral_eq_mellin χ)
  rw [heq]
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

/-- The Abel integral is the `L`-function on the whole half-plane `Re s > 0`. -/
theorem characterAbelIntegral_eq_LFunction_of_pos (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    characterAbelIntegral χ s = DirichletCharacter.LFunction χ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ (characterAbelIntegral χ) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (characterAbelIntegral_differentiableAt χ hχ hz).differentiableWithinAt
  have heq : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] characterAbelIntegral χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact (characterAbelIntegral_eq_LFunction χ hχ hz).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) heq hs).symm

/-- **Convexity-free bound.** `‖L(s, χ)‖ ≤ q ‖s‖ / Re s` for `χ ≠ 1` and `Re s > 0`. -/
theorem norm_LFunction_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [← characterAbelIntegral_eq_LFunction_of_pos χ hχ hs]
  exact characterAbelIntegral_norm χ hχ hs

/-- `‖L(1, χ)‖ ≤ 1 + log q` for a nontrivial Dirichlet character `χ` modulo `q`. -/
theorem norm_LFunction_one_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 1 + Real.log q := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  rw [← characterAbelIntegral_eq_LFunction_of_pos χ hχ (by norm_num), characterAbelIntegral,
    one_mul]
  have hint := characterAbelKernel_integrable χ hχ (s := 1) (by norm_num)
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
          rw [characterAbelKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          norm_num
          calc ‖characterSummatory χ t‖ * (t ^ 2)⁻¹ ≤ t * (t ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (characterSummatory_norm_le_self χ ht0.le)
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
          have := characterAbelKernel_norm_le χ hχ 1 (hq1.trans_lt ht)
          norm_num at this ⊢
          exact this
      _ = 1 := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hq0]
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
          field_simp

end Continuation

end SectionConjecture.Standard.CyclotomicClassNumber
