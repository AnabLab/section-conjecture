import SectionConjecture.LogBound.LegendreBlock.RegularFibre
import SectionConjecture.LogBound.LegendreBlock.Moderate
import OAI.AlgebraicGeometry.ZilberPink.Availability.MetricData
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport

/-!
# The metric data of the paired Legendre variation

Use a single boundary variation throughout a window. The identity
de Rham frame adapts the filtration at every point, so only one
height bound is needed for it.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open HodgeMetric Availability FlagGeneration.GrowthBounds
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Matrix

local instance : HodgeMetric.Rules := HodgeMetric.rules

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}

namespace Pair
variable (a : Pair c)

/-- Difference of the two Legendre gradings in target, source order. -/
def degrees (i : Ix × Ix) : ℤ := ![1,0] i.1 + -![1,0] i.2

theorem adapts : a.variation.Adapts 1 degrees := by
  intro x _
  rw [a.filtration, Matrix.map_one _ (map_zero x) (map_one x), FlagInterpolation.push_one]
  rfl

variable [Tangent.Current] (G : VariationBase (chart c)) {b : NearbyMark (chart c)}
    (C : BoundaryVariation b a.variation) (S : Set (chart c).D.Mark)

/-- Package the actual boundary variation with its original markings. -/
def estimate (q K : ℕ) : HodgeEstimate (Ix × Ix) where
  E := E
  ι := Unit
  B := chart c
  G := G
  b := b
  V := a.variation
  c := C
  g := 1
  e := degrees
  K := K
  q := q
  S := S

theorem frame (q K : ℕ) (y : (chart c).D.Mark) :
    (a.estimate G C S q K).frame y = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- Uniformity is only used at index zero. Retain the actual
semialgebraic placements and the same chosen boundary variation. -/
theorem estimate_good (gen : G.Generates a.variation.toArithmeticSystem) (hS : Window S) :
    ∃ q K d, (a.estimate G C S q K).Good d := by
  have upper : Coefficients.Moderate a.variation.P :=
    (hom_good _ a.x₁ a.x₂ a.model.ok).moderate
  have h := uniform C a.good upper gen
  obtain ⟨q,hq⟩ := HeightBound.exists_height (1 : Matrix (Ix × Ix) (Ix × Ix) (chart c).A)
  obtain ⟨k, hk⟩ := h.cuspEstimate hS (.const q)
  refine ⟨q, k.eval 0, max (k.eval 0) a.variation.pairing.L, a.good, hk 0, a.adapts, hq,
    le_max_left .., ?_, le_max_right ..⟩
  change a.variation.w.natAbs ≤ _
  rw [a.weight]
  exact Nat.zero_le _

/-- The calibration and the estimate can be chosen after fixing the
nearby marking and the window of admissible centres. -/
theorem metric (hc : (c : ℂ)^2 ≠ 1)
    (b : NearbyMark (chart c)) {S : Set (chart c).D.Mark} (hS : Window S) :
    ∃ (G : VariationBase (chart c)) (C : BoundaryVariation b a.variation) (q K d : ℕ),
      G.center none = 1 ∧ G.Generates a.variation.toArithmeticSystem ∧
        (a.estimate G C S q K).Good d := by
  obtain ⟨G, atOne, gen⟩ := a.calibration hc
  let C := a.good.boundaryVariation b
  obtain ⟨q, K, d, ready⟩ := a.estimate_good G C S gen hS
  exact ⟨G, C, q, K, d, atOne, gen, ready⟩

end Pair

/-- One nearby marking and one boundary variation work on every
window, with window-dependent numerical bounds. -/
theorem metric_exists (hc : c ≠ 0) (reg : (c : ℂ)^2 ≠ 1) :
    letI := Tangent.Edge.current
    ∃ (a : Pair c) (G : VariationBase (chart c)) (b : NearbyMark (chart c))
      (C : BoundaryVariation b a.variation),
      G.center none = 1 ∧ G.Generates a.variation.toArithmeticSystem ∧
      ∀ S : Set (chart c).D.Mark, Window S → ∃ q K d, (a.estimate G C S q K).Good d := by
  let := Tangent.Edge.current
  obtain ⟨a⟩ := pair_exists hc
  obtain ⟨G, atOne, gen⟩ := a.calibration reg
  let b := nearbyMark (chart c)
  let C := a.good.boundaryVariation b
  exact ⟨a, G, b, C, atOne, gen, fun S => a.estimate_good G C S gen⟩

end
end SectionConjecture.LogBound.LegendreBlock
