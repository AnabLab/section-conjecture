import SectionConjecture.LogBound.PriceRows.Tagged
import SectionConjecture.LogBound.RowLaws.Parameters
import SectionConjecture.LogBound.RowLaws.Angles

/-!
# The actual row samples on the two channels

Section 23.8 and [S], lines 4276–4339. Original laws access
only the embedding at the indicated place and the prescribed
sampled data at that place.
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

/-- Data accessible to a single complex row. -/
abbrev Arch (I : Type) :=
  ((I × JointSampling.Arch) × UnitAddTorus (Fin c.ordinary) ×
    Copy (Warm none (VolumeComparison.tick b))) × UnitAddTorus (Fin c.privateDim)

/-- Data accessible to a row at the receiver. -/
abbrev Frost (I : Type) (p : ℕ) [Fact p.Prime] :=
  ((I × JointSampling.Receive p) ×
    (∀ a, Copy (Warm (JointSampling.prime p) (c.charge b a)))) × UnitAddTorus (Fin c.privateDim)

/-- Original complex distribution for the given label. -/
abbrev archLaw : Measure (Arch c b I) :=
  extend ((Measure.dirac i).prod (sky qbar none))
    (Kernel.const _ (law c.ordinary) ×ₖ atInfinity r (VolumeComparison.tick_pos b) I)
    (law c.privateDim)

/-- Original distribution for the given label at a receiver. -/
abbrev frostLaw (p : ℕ) [Fact p.Prime] : Measure (Frost c b I p) :=
  extend ((Measure.dirac i).prod (sky qbar (JointSampling.prime p)))
    (atPlace r (JointSampling.prime p) (c.charge_pos b) I) (law c.privateDim)

/-- The original complex distribution has unit mass. -/
theorem arch_prob : IsProbabilityMeasure (archLaw c r b i) := by
  have : IsProbabilityMeasure (sky qbar none) := instIsProbabilityMeasureRingHomCompletedAtSky _
  unfold archLaw
  infer_instance

/-- The original receiver distribution has unit mass. -/
theorem frost_prob : IsProbabilityMeasure (frostLaw c r b i p) := by
  have : IsProbabilityMeasure (sky qbar (JointSampling.prime p)) :=
    instIsProbabilityMeasureRingHomCompletedAtSky _
  unfold frostLaw
  infer_instance

variable {J : Type} [Fintype J] {m : ℕ}

/-- Use this row's fixed slots and powers. -/
def colors (a : Angles c.ordinary c.privateDim m) (e : Fin m ≃ J)
    (z : Arch c b I) : Palette qbar (VolumeComparison.tick b) J :=
  ((z.1.1.2, decode _ z.1.2.2), a.tint e (z.1.2.1, z.2))

/-- Use the indicated level of the fixed tuple. -/
def price (a : c.Λ) (z : Frost c b I p) :
    Slip qbar (JointSampling.prime p) (c.charge b a) :=
  (z.1.1.2, decode _ (z.1.2 a))

/-- Projection to the original angular law at this row. -/
theorem colors_law (a : Angles c.ordinary c.privateDim m) (e : Fin m ≃ J) :
    MeasurePreserving (colors c b a e) (archLaw c r b i)
      (((r.sheet _ (VolumeComparison.tick_pos b)).joint none trivial).prod (hue J)) :=
  palette r i (law c.privateDim) (VolumeComparison.tick_pos b)
    (law c.ordinary) (a.tint_preserving e)

/-- Projection to the specified receiver charge. -/
theorem price_law (a : c.Λ) :
    MeasurePreserving (price c b a) (frostLaw c r b i p)
      ((r.sheet _ (c.charge_pos b a)).joint (JointSampling.prime p) trivial) :=
  slip r i (law c.privateDim) (JointSampling.prime p) (c.charge_pos b) a

variable [MeasurableSingletonClass I] {q : ℝ}

/-- Use the actual division record even if the complex tests
and their slots depend on it. -/
theorem arch_tag (f : I → Arch c b I → ℝ) (h : Fund (archLaw c r b i) (f i) q) :
    Fund (archLaw c r b i) (fun z => f z.1.1.1 z) q := by
  have : IsProbabilityMeasure (sky qbar none) := instIsProbabilityMeasureRingHomCompletedAtSky _
  exact tagged i (sky qbar none)
    (Kernel.const _ (law c.ordinary) ×ₖ atInfinity r (VolumeComparison.tick_pos b) I)
    (law c.privateDim) f h

/-- The same label also specifies the actual receiver test. -/
theorem frost_tag (f : I → Frost c b I p → ℝ) (h : Fund (frostLaw c r b i p) (f i) q) :
    Fund (frostLaw c r b i p) (fun z => f z.1.1.1 z) q := by
  have : IsProbabilityMeasure (sky qbar (JointSampling.prime p)) :=
    instIsProbabilityMeasureRingHomCompletedAtSky _
  exact tagged i (sky qbar (JointSampling.prime p))
    (atPlace r (JointSampling.prime p) (c.charge_pos b) I) (law c.privateDim) f h

end
end SectionConjecture.LogBound.PriceRows
