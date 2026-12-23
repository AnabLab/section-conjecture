import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Error allocation for preparing the complex boundary

Lemma 21.1 (`lem:depth`) and addendum Lemma 17. Work directly with
the distance functions of the ideal and realized states, so that
different registers and dimensions can occur in the same expression.
-/

open Filter Topology MeasureTheory

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω]

/-- A finite expression with per-occurrence RMS error at most ε.
A node records the bound from separate isometries or interpolation.
The children may use the same seeds and the same phases repeatedly.
Only the resulting distances need be measurable. -/
inductive Expression (μ : Measure Ω) (ε : ℝ) : (Ω → ℝ) → ℕ → Prop
  | leaf (f : Ω → ℝ) (nonneg : ∀ w, 0 ≤ f w)
      (integrable : Integrable (fun w => f w ^ 2) μ)
      (small : (∫ w, f w ^ 2 ∂μ) ≤ ε ^ 2) : Expression μ ε f 1
  | node {m : ℕ} (f : Ω → ℝ) (nonneg : ∀ w, 0 ≤ f w)
      (integrable : Integrable (fun w => f w ^ 2) μ)
      (g : Fin m → Ω → ℝ) (n : Fin m → ℕ)
      (children : ∀ i, Expression μ ε (g i) (n i))
      (bound : ∀ w, f w ≤ ∑ i, g i w) : Expression μ ε f (∑ i, n i)

/-- Convert between the root mean square bound of addendum Lemma 17 and
the corresponding bound on the integral of the square in Lemma 21.1. -/
lemma lpNorm_two_le_iff_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {b : ℝ} (hb : 0 ≤ b) :
    lpNorm f 2 μ ≤ b ↔ (∫ w, f w ^ 2 ∂μ) ≤ b ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf, ← Real.sqrt_le_left hb]
  norm_num [Real.sqrt_eq_rpow, one_div]

/-- For the nonnegative distances in addendum Lemma 17, measurability
of the square suffices to recover measurability of the distance. -/
private lemma memLp_two_of_nonneg {μ : Measure Ω} {f : Ω → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hi : Integrable (fun w => f w ^ 2) μ) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq ?_).2 hi
  simpa only [Function.comp_def, Real.sqrt_sq (hf _)] using
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable

/-- Lemma 21.1 (`lem:depth`), addendum Lemma 17. Apply Minkowski
to the finite tree with n leaf occurrences. There is no independence
assumption, and n can grow with the required accuracy. -/
theorem Expression.estimate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 ≤ ε) {f : Ω → ℝ} {n : ℕ} (h : Expression μ ε f n) :
    (∫ w, f w ^ 2 ∂μ) ≤ ((n : ℝ) * ε) ^ 2 := by
  have aux : (∀ w, 0 ≤ f w) ∧ Integrable (fun w => f w ^ 2) μ ∧
      lpNorm f 2 μ ≤ (n : ℝ) * ε := by
    induction h with
    | leaf f hf hi small =>
      refine ⟨hf, hi, ?_⟩
      rw [Nat.cast_one, one_mul]
      exact (lpNorm_two_le_iff_integral_sq_le
        (memLp_two_of_nonneg hf hi).aestronglyMeasurable hε).2 small
    | node f hf hi g n _ bound ih =>
      refine ⟨hf, hi, ?_⟩
      have hg : ∀ i ∈ Finset.univ, MemLp (g i) 2 μ :=
        fun i _ => memLp_two_of_nonneg (ih i).1 (ih i).2.1
      calc
        lpNorm f 2 μ ≤ lpNorm (∑ i, g i) 2 μ := by
          apply lpNorm_mono_real (memLp_finsetSum' _ hg)
          intro w
          rw [Real.norm_of_nonneg (hf w), Finset.sum_apply]
          exact bound w
        _ ≤ ∑ i, lpNorm (g i) 2 μ := lpNorm_sum_le hg (by norm_num)
        _ ≤ ∑ i, (n i : ℝ) * ε := Finset.sum_le_sum fun i _ => (ih i).2.2
        _ = ((∑ i, n i : ℕ) : ℝ) * ε := by rw [Nat.cast_sum, Finset.sum_mul]
  obtain ⟨hf, hi, hle⟩ := aux
  exact (lpNorm_two_le_iff_integral_sq_le (memLp_two_of_nonneg hf hi).aestronglyMeasurable
    (mul_nonneg (Nat.cast_nonneg n) hε)).1 hle

end

end SectionConjecture.LogBound.Flags.PhaseTests
