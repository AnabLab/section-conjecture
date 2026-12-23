import SectionConjecture.LogBound.PriceRows.Coordinates
import SectionConjecture.LogBound.RowTests.Minor

/-!
# Ordinary minor tests with the actual embedding law

Section 17.3 and §23.8. Pull back the ordinary minor
estimate to the complex channel before conditioning.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open MeasureTheory ProbabilityTheory Filter JointPlan RowLaws
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags.PhaseTests

attribute [local instance] Parameters.finite infinity_markov place_markov

variable (c : Parameters) {p : ℕ} [Fact p.Prime]
  {I : Type} [MeasurableSpace I]
  (r : Roof qbar Set.univ) (b : ℕ) (i : I)

/-- At a fixed alternative the original embedding has the full
distribution on any auxiliary number field. -/
theorem ground {K : Type} [Field K] [NumberField K] (ι : K →+* qbar) :
    MeasurePreserving (fun z => z.1.1.2.comp ι) (archLaw c r b i) (sky K none) := by
  have : IsProbabilityMeasure (sky qbar none) := instIsProbabilityMeasureRingHomCompletedAtSky _
  have hp := extend_base ((Measure.dirac i).prod (sky qbar none))
    (Kernel.const _ (law c.ordinary) ×ₖ atInfinity r (VolumeComparison.tick_pos b) I)
    (law c.privateDim)
  exact (sky_pull none ι).comp (measurePreserving_snd.comp hp)

/-- All the algebraic entries and nonzero minors whose logarithms
are tested at the common centre, at one alternative. -/
structure Minors where
  K : Type
  [field : Field K]
  [number : NumberField K]
  ι : K →+* qbar
  J : Type
  [finite : Fintype J]
  val : J → K

attribute [local instance] Minors.field Minors.number Minors.finite

namespace Minors

open RowTests
variable (t : Minors) (T : ℝ)

/-- The original indicator before conditioning. -/
def indicator (T : ℝ) :=
  (ordinary t.val T)ᶜ.indicator (fun _ => (1 : ℝ))

/-- Sample the indicator at the full complex embedding. -/
def test (z : Arch c b I) := t.indicator T (z.1.1.2.comp t.ι)

omit [MeasurableSpace I] in
/-- Success gives strict bounds for all the listed entries. -/
theorem success {z : Arch c b I} (h : t.test c b T z < 1) :
    ∀ j, |Real.log ‖z.1.1.2 (t.ι (t.val j))‖| < T := by
  change z.1.1.2.comp t.ι ∈ ordinary t.val T
  by_contra he
  simp [test, indicator, he] at h

/-- A finite initial estimate, including before the height
control is available at the given scale. -/
theorem initial : Fund (archLaw c r b i) (t.test c b T) 1 := by
  have : IsProbabilityMeasure (sky t.K none) := instIsProbabilityMeasureRingHomCompletedAtSky _
  have h : Fund (sky t.K none) (t.indicator T) 1 :=
    (Fund.const zero_le_one).mono Integrable.of_finite.aemeasurable
      (Eventually.of_forall fun z => by
        by_cases hz : z ∈ ordinary t.val T <;> simp [indicator, hz])
  exact h.comp (ground c r b i t.ι)

variable {B : Scales.Band} {k u P : ℝ} {x : RowCost.Input B k u}

/-- The estimated weight of an actual failure. -/
theorem bound (hk : 1 ≤ k) (hρ : x.ρ ≤ 1) (hp : 0 ≤ P)
    (hh : ∑ j, Arith.height (t.val j) ≤ P * k ^ (B.τ₁ / 2) * x.H) :
    Fund (archLaw c r b i) (t.test c b (k ^ (B.α + 10 * B.upper)))
      (2 * P * k ^ (-9 * B.upper)) :=
  (minors t.val hk hρ hp hh).comp (ground c r b i t.ι)

end Minors

end
end SectionConjecture.LogBound.PriceRows
