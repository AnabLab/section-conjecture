import SectionConjecture.LogBound.PriceChange.Joint
import SectionConjecture.LogBound.LeafLinks.System

/-!
# The supported template system

Section 23.8 and addendum Supplement 4. All selected scales
have a supported system with the original side and temperature.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open PeriodBounds.ExactCosts Arith Schanuel Schanuel.ThermalPrice

local instance companionLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {k : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {v : ∀ i, Thermal (tick (τ i))} {R : Roof qbar Set.univ}
    {a : Sample k U τ v} (d : Companion R a)

/-- The supported profile and the flag template laws give one
system on the very same charge scale as the original sample. -/
def Companion.ghz : GHZ.System d.sample.c.pod.W :=
  (d.sample.ghz_of_priceBounds d.step d.bounds).some

end
end SectionConjecture.LogBound.ThermalSamples
