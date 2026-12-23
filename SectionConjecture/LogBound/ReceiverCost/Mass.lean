import SectionConjecture.LogBound.Construction.Conditioning
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws

/-!
# Using the counted events in the actual marginal law

Proposition 12.1 (`prop:two`), (12.3) and §23.8. The
count from a marked closed point already includes all lifts in
the recorded fibre. Do not condition again on a single lift.
-/

namespace SectionConjecture.LogBound.ReceiverCost

noncomputable section

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith
open scoped EmbeddingLaw
open Construction

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {K : Type} [Field K] [NumberField K] {L : ℝ}

/-- The Haar law gives exactly the relative count of embeddings,
including at a finite place. -/
theorem fraction (v : RPlace) (s : Set (K →+* completedAt v)) :
    (sky K v).real s = (Nat.card s : ℝ) / Nat.card (K →+* completedAt v) := by
  classical
  have h : sky K v s = s.ncard / (Module.finrank ℚ K : ENNReal) := by
    rw [sky, Measure.map_apply (EmbeddingLaw.meas_pull _) s.toFinite.measurableSet]
    exact EmbeddingLaw.shower_count _ s
  rw [Measure.real, h, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    NumberField.Embeddings.card, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Register a whole event whose mass has already been counted.
The single record represents the entire event. -/
def counted {s : Set X} (hs : MeasurableSet s) (hL : 0 ≤ L) (h : 1 ≤ L * μ.real s) :
    Sheets μ L where
  H := Unit
  Z := Unit
  record := id
  stable := by intro g i j he; exact Subsingleton.elim _ _
  hit := ()
  lift _ := s
  measurable _ := hs
  disjoint := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  a := μ.real s
  nonneg := measureReal_nonneg
  lower _ := le_rfl
  cost := hL
  enough := by simpa using h

/-- The experiment really conditions on exactly the counted set. -/
theorem event {s : Set X} (hs : MeasurableSet s) (hL : 0 ≤ L) (h : 1 ≤ L * μ.real s) :
    (counted hs hL h).event = s := by
  ext x
  simp [Sheets.event, counted]

/-- Restrict to the finite field where the split-sheet event was
defined. A larger embedding and any other unobserved coordinates
of the price law keep the same event mass. -/
theorem projected {v : RPlace} {π : X → (K →+* completedAt v)}
    (hπ : MeasurePreserving π μ (sky K v)) (s : Set (K →+* completedAt v))
    (hL : 0 ≤ L) (h : 1 ≤ L * ((Nat.card s : ℝ) / Nat.card (K →+* completedAt v))) :
    ∃ c : Sheets μ L, c.event = π ⁻¹' s := by
  have hs := s.toFinite.measurableSet
  have hh : 1 ≤ L * μ.real (π ⁻¹' s) := by
    rw [Measure.real, hπ.measure_preimage hs.nullMeasurableSet, ← Measure.real, fraction]
    exact h
  exact ⟨_, event (hs.preimage hπ.measurable) hL hh⟩

end
end SectionConjecture.LogBound.ReceiverCost
