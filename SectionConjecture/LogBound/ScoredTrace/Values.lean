import SectionConjecture.LogBound.Volume.Pivots
import SectionConjecture.LogBound.TraceRows.Conditional

/-!
# The trace loss on the original sample

Lemma 22.4. Both endpoint means are evaluated before taking the positive part.
-/

namespace SectionConjecture.LogBound.ScoredTrace

noncomputable section

open Filter MeasureTheory Set
variable {Ω Y : Type} {n : ℕ} {R : ℝ}

/-- The working event and the two original finite lists of
internal log volumes at a fixed mesh and replica. -/
structure Readings (Ω : Type) (n : ℕ) where
  active : Set Ω
  arc : Ω → Fin n → ℝ
  common : Ω → Fin n → ℝ

namespace Readings

variable (d : Readings Ω n)

/-- Lemma 22.4 uses the positive part after taking both means. -/
def loss (R : ℝ) := d.active.indicator fun z =>
  max (Volume.score R (d.arc z) - Volume.score R (d.common z)) 0

/-- The loss on a working point with no further change of sign. -/
theorem at_work {z : Ω} (h : z ∈ d.active) :
    d.loss R z = max (Volume.score R (d.arc z) - Volume.score R (d.common z)) 0 :=
  Set.indicator_of_mem h _

/-- The loss vanishes off the working event. -/
theorem off {z : Ω} (h : z ∉ d.active) : d.loss R z = 0 := Set.indicator_of_notMem h _

/-- Positivity for the actual charged function. -/
theorem nonneg (R : ℝ) (z : Ω) : 0 ≤ d.loss R z := by
  by_cases h : z ∈ d.active
  · rw [d.at_work h]
    exact le_max_right _ _
  · exact (d.off h).ge

/-- Restrict all observations to a conditional sample. -/
def pull (f : Y → Ω) : Readings Y n := ⟨f ⁻¹' d.active, d.arc ∘ f, d.common ∘ f⟩

/-- Restriction preserves the loss including the cutoff. -/
theorem pull_loss (R : ℝ) (f : Y → Ω) (y : Y) :
    (d.pull f).loss R y = d.loss R (f y) := by
  by_cases h : f y ∈ d.active
  · exact ((d.pull f).at_work h).trans (d.at_work h).symm
  · exact ((d.pull f).off h).trans (d.off h).symm

/-- Coordinatewise measurability suffices, with no independence
or common exceptional set assumed for the two lists. -/
theorem measurable [MeasurableSpace Ω] {μ : Measure Ω} (R : ℝ)
    (h : MeasurableSet d.active) (ha : ∀ i, AEMeasurable (fun z => d.arc z i) μ)
    (hb : ∀ i, AEMeasurable (fun z => d.common z i) μ) :
    AEStronglyMeasurable (d.loss R) μ := by
  have hm (f : Ω → Fin n → ℝ) (hf : ∀ i, AEMeasurable (fun z => f z i) μ) :
      AEMeasurable (fun z => Volume.score R (f z)) μ := by
    unfold Volume.score
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      aemeasurable_const.mul ((hf i).div_const R)
  exact (((hm _ ha).sub (hm _ hb)).max aemeasurable_const).aestronglyMeasurable.indicator h

end Readings

end
end SectionConjecture.LogBound.ScoredTrace
