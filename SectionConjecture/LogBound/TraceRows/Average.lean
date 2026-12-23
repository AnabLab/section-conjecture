import SectionConjecture.LogBound.TraceRows.Conditional
import SectionConjecture.LogBound.TraceRows.Mixture
import SectionConjecture.LogBound.TraceRows.Slots
import SectionConjecture.LogBound.PriceRows.Coordinates

/-!
# The trace inequality on the original complex experiment

Lemma 22.4, §23.5 and §23.8. Apply the trace inequality at
each fixed value of the other complex variables, before any
conditional losses.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open MeasureTheory ProbabilityTheory
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw
open JointPlan RowLaws PriceRows Flags.PhaseTests

variable {g m : ℕ} {c : Parameters} {I : Type} [Fintype I] [MeasurableSpace I]
  [MeasurableSingletonClass I] (s : Slots c g) (R : Roof qbar Set.univ) (b : ℕ)

/-- Fix the full complex embedding, the local price, all the
other angles and all the private angles in the inner integral. -/
abbrev Slots.Outer :=
  (JointSampling.Arch × Copy (Warm none (VolumeComparison.tick b))) × s.Other

/-- The unconditional distribution of all the remaining data. -/
abbrev Slots.outerLaw : Measure (s.Outer b) :=
  ((sky qbar none) ⊗ₘ encode ((R.sheet _ (VolumeComparison.tick_pos b)).law
    none trivial)).prod s.otherLaw

/-- The data for the outer integral have total mass one. -/
theorem Slots.outer_prob : IsProbabilityMeasure (s.outerLaw R b) := by
  have : IsMarkovKernel ((R.sheet _ (VolumeComparison.tick_pos b)).law none trivial) :=
    Sheet.markov _ _ _
  have : IsProbabilityMeasure (sky qbar none) := instIsProbabilityMeasureRingHomCompletedAtSky _
  unfold Slots.outerLaw
  infer_instance

/-- The original observation with the perturbation restored to
its prescribed slots. Its first coordinate reads the same label. -/
def Slots.recover (z : s.Outer b × I × UnitAddTorus (Fin g)) : Arch c b I :=
  pack (z.2.1, z.1.1, s.combine (z.1.2, z.2.2))

/-- The original complex marginal splits exactly, before
imposing the working condition. -/
theorem Slots.recover_law :
    MeasurePreserving (s.recover (I := I) b)
      ((s.outerLaw R b).prod ((tags I).prod (law g)))
      (average (archLaw c R b)) := by
  have : IsMarkovKernel ((R.sheet _ (VolumeComparison.tick_pos b)).law none trivial) :=
    Sheet.markov _ _ _
  have : IsProbabilityMeasure (sky qbar none) := instIsProbabilityMeasureRingHomCompletedAtSky _
  exact decompose (sky qbar none)
    (encode ((R.sheet _ (VolumeComparison.tick_pos b)).law none trivial))
    (law c.ordinary) (law c.privateDim) s.combine_law

attribute [local instance] Slots.outer_prob
variable [Nonempty I] {K L M A : ℝ} {r : Region g}

/-- Lemma 22.4 on the original observation. In particular the
label and perturbation are integrated jointly even when their
individual losses need not be small. -/
theorem Slots.integrate {f : Arch c b I → ℝ}
    (hn : ∀ᵐ z ∂average (archLaw c R b), 0 ≤ f z)
    (hf : Integrable f (average (archLaw c R b)))
    (hr : r.Controls m K L M A) (hm : 1 ≤ m) (hp : 0 ≤ fee m K L M A)
    (hs : ∀ᵐ x ∂s.outerLaw R b, Slice r m K L M ((tags I).prod (law g))
      (fun y => f (s.recover b (x, y)))) :
    Fund (average (archLaw c R b)) f (fee m K L M A) :=
  TraceRows.integrate (s.recover_law R b) hn hf hr hm hp hs

end
end SectionConjecture.LogBound.TraceRows
