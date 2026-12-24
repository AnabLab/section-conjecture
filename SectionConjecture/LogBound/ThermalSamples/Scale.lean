import SectionConjecture.LogBound.ThermalSamples.Cloud
import SectionConjecture.LogBound.ThermalSamples.Template
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ArchimedeanBound
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.RationalMatching

/-!
# Reindex the chosen thermal prices without resampling

Section 23.8 and addendum Supplement 4. The common thermal
scale is built over the image of the actual cloud ultrafilter.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter MeasureTheory
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison PeriodBounds.ExactCosts Arith
open HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice
open FlagTests
open scoped Topology EmbeddingLaw

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {x : ℝ} {u : Ultrafilter ℕ} {R : Roof qbar Set.univ}

/-- Data actually used at the complex place. The exponents
of the old and new cloud indices have to agree, as do the
prices on the original subsequence. -/
structure Sample (x : ℝ) (u : Ultrafilter ℕ) (τ : ℕ → ℕ)
    (v : ∀ i, Thermal (tick (τ i))) where
  c : GateScale x
  filter : c.pod.b.U = u.map τ
  east : ∀ b, c.pod.s b = .east
  value : ∀ i, HEq (c.pod.p (τ i)) (v i)
  matched : c.fuel.MatchedTemperature
  laws : Fact (FlagTemplateLaws c.fuel.C)

/-- A completion at omitted days exists using the given
roof, without a change at any day of the retained cloud. -/
theorem available (R : Roof qbar Set.univ) (b : ℕ) : Nonempty (Thermal (tick b)) := by
  let D := R.sheet _ (tick_pos b)
  let σ : qbar →+* completedAt none := R.bench.incl
  have := (D.markov none D.arch).isProbabilityMeasure σ
  obtain ⟨v, _⟩ := Measure.nonempty_support
    (IsProbabilityMeasure.ne_zero (D.law none D.arch σ))
  exact ⟨v⟩

/-- Transport the original price data through the thinning
map. The template law gives both the ceiling and the matched
temperature for the very same price system. -/
theorem sample (L : Lease R none trivial) (hx : 2 ≤ x) (hu : u.toFilter ≤ atTop)
    {τ : ℕ → ℕ} (ht : StrictMono τ) (v : ∀ i, Thermal (tick (τ i)))
    (h : ∀ᶠ i in u, v i ∈ L.good (tick (τ i)) (tick (τ i))) :
    Nonempty (Sample x u τ v) := by
  obtain ⟨oil, hv⟩ := extend (available R) ht v
  let w := PriceSelection.Wick.simple (one_le_two.trans hx) (free hu ht)
  let c := GateScaleOf w hx oil
  have he : ∀ᶠ b in u.map τ, oil b ∈ L.good (tick b) (tick b) := by
    apply days.mpr
    filter_upwards [h] with i hi
    exact (hv i).symm ▸ hi
  have hm : ∀ᶠ i in c.fuel.C.U, ∃ Q ∈ L.good (c.fuel.C.step i) (c.fuel.C.t i),
      Matches c.fuel.C.fire (c.fuel.C.price i) Q :=
    he.mono fun b hb => ⟨oil b, hb, Matches.arch _⟩
  refine ⟨c, rfl, fun b => rfl, fun i => heq_of_eq (hv i), ?_, ?_⟩
  · exact Ceiling.matchedTemperature R _ (L.ceiling _ hm) rfl
  · exact ⟨L.flagTemplateLaws _ ValuationType.armed_arch hm⟩

end
end SectionConjecture.LogBound.ThermalSamples
