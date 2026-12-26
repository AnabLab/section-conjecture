import SectionConjecture.LogBound.ThermalSamples.Scale

/-!
# Extending the thermal prices with pointwise bounds

Section 23.8 and addendum Supplement 4. Keep the roof fixed on
the entire sequence. A price from the support on each omitted
day carries the same upper and kernel bounds as the retained
prices, including the days outside the eventual template test.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter MeasureTheory
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison PeriodBounds.ExactCosts Arith
open HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice
open FlagTests
open scoped Topology EmbeddingLaw

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {x : ℝ} {u : Ultrafilter ℕ} {R : Roof qbar Set.univ}

/-- On any omitted day, choose a price satisfying both support bounds
for the distinguished embedding of the same roof. -/
theorem available_supported (R : Roof qbar Set.univ) (b : ℕ) :
    Nonempty {P : Thermal (tick b) // ∃ σ, ExactCosts.PriceBounds R.bench none σ P} := by
  let D := R.sheet _ (tick_pos b)
  let σ : qbar →+* completedAt none := R.bench.incl
  have := (D.markov none D.arch).isProbabilityMeasure σ
  obtain ⟨P, hP⟩ := Measure.nonempty_support
    (IsProbabilityMeasure.ne_zero (D.law none D.arch σ))
  exact ⟨P, σ, (D.kind none D.arch σ).perks P hP⟩

/-- The retained prices extend unchanged to a sample with the same
thermal and placement scale and the roof bounds at every index. -/
theorem sample_supported (L : Lease R none trivial) (hx : 2 ≤ x) (hu : u.toFilter ≤ atTop)
    {τ : ℕ → ℕ} (ht : StrictMono τ) (v : ∀ i, Thermal (tick (τ i)))
    (h : ∀ᶠ i in u, v i ∈ L.good (tick (τ i)) (tick (τ i)))
    (hv : ∀ i, ∃ σ, ExactCosts.PriceBounds R.bench none σ (v i)) :
    ∃ a : Sample x u τ v, a.c.pod.b.step = a.c.pod.b.eps ∧
      ∀ b, ∃ σ, ExactCosts.PriceBounds R.bench none σ (a.c.pod.p b) := by
  obtain ⟨P, hP⟩ := extend (available_supported R) ht (fun i => ⟨v i, hv i⟩)
  let oil := fun b => (P b).val
  have ho (i : ℕ) : oil (τ i) = v i := congrArg Subtype.val (hP i)
  let w := PriceSelection.Wick.simple (one_le_two.trans hx) (free hu ht)
  let c := GateScaleOf w hx oil
  have he : ∀ᶠ b in u.map τ, oil b ∈ L.good (tick b) (tick b) := by
    apply days.mpr
    filter_upwards [h] with i hi
    exact (ho i).symm ▸ hi
  have hm : ∀ᶠ i in c.fuel.C.U, ∃ Q ∈ L.good (c.fuel.C.step i) (c.fuel.C.t i),
      Matches c.fuel.C.fire (c.fuel.C.price i) Q :=
    he.mono fun b hb => ⟨oil b, hb, Matches.arch _⟩
  let a : Sample x u τ v :=
    ⟨c, rfl, fun _ => rfl, fun i => heq_of_eq (ho i),
      Ceiling.matchedTemperature R _ (L.ceiling _ hm) rfl,
      ⟨L.flagTemplateLaws _ ValuationType.armed_arch hm⟩⟩
  exact ⟨a, rfl, fun b => (P b).property⟩

end
end SectionConjecture.LogBound.ThermalSamples
