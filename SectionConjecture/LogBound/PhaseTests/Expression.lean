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

/-- Lemma 21.1 (`lem:depth`), addendum Lemma 17. Apply Minkowski
to the finite tree with n leaf occurrences. There is no independence
assumption, and n can grow with the required accuracy. -/
theorem Expression.estimate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 ≤ ε) {f : Ω → ℝ} {n : ℕ} (h : Expression μ ε f n) :
    (∫ w, f w ^ 2 ∂μ) ≤ ((n : ℝ) * ε) ^ 2 := by
  sorry

end

end SectionConjecture.LogBound.Flags.PhaseTests
