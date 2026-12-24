import SectionConjecture.LogBound.Matched.Law
import SectionConjecture.LogBound.PriceRows.Coordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
import OAI.NumberTheory.Transcendence.PeriodBounds.OriginalSpacesProofs

/-!
# Template losses at the original day parameter

Section 23.8. The time in the template stays equal to the
unscaled cloud parameter at both places.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter MeasureTheory
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw Topology ENNReal
open FlagTests

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
variable {R : Roof qbar Set.univ} {v : RPlace} (L : Lease R v trivial) (t : ℕ → ℝ)

/-- Failure of the template test at one place, before
restricting the embedding to a marked set. -/
def bad (b : ℕ) : Set ((qbar →+* completedAt v) × Warm v (t b)) :=
  (Prod.snd ⁻¹' L.good (tick b) (t b))ᶜ

/-- This event is measurable even for a thermal price
depending on the chosen embedding. -/
theorem bad_measurable (b : ℕ) : MeasurableSet (bad L t b) :=
  ((L.measurable _ _).preimage measurable_snd).compl

/-- The same template argument applies at the original
temperature and at each fixed positive multiple of it. -/
theorem vanishes (ht : ∀ b, 0 < t b)
    (hb : ∃ c, ∀ᶠ b in atTop, t b ≤ c * tick b) :
    Tendsto (fun b => ((R.sheet _ (ht b)).joint v trivial) (bad L t b))
      atTop (𝓝 0) := by
  have h := L.mass atTop tick t tick_pos ht tick_tendsto hb
  have hu := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h (by simp)
  rw [tsub_self] at hu
  exact hu.congr fun b => by
    have := Matched.probability (R.sheet _ (ht b)) v trivial
    rw [bad, prob_compl_eq_one_sub ((L.measurable _ _).preimage measurable_snd)]

/-- The original mass of failure may be multiplied by the
conditioning cost at this scale. Its dependence on the fixed
marked point is harmless. -/
theorem restricted (ht : ∀ b, 0 < t b)
    (hb : ∃ c, ∀ᶠ b in atTop, t b ≤ c * tick b)
    {C : ℝ} {e : ℕ → ℝ≥0∞}
    (he : ∀ b, e b ≤ ENNReal.ofReal C *
      ((R.sheet _ (ht b)).joint v trivial) (bad L t b)) :
    Tendsto (fun b => (e b).toReal) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    (vanishes L t ht hb) (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  have hz : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) he
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz

end
end SectionConjecture.LogBound.ThermalSamples
