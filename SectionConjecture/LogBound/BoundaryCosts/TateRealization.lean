import SectionConjecture.LogBound.BoundaryCosts.SeedSampling
import SectionConjecture.LogBound.BoundaryCosts.ScalarSlot

/-!
# Install scalar gates that use the cusp variable only

The scalar family on the arithmetic board is stationary in the
sampling angle because its gates are renamed one-variable gates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts.Physical

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation HodgeBounds.FourierGates HodgeBounds HodgeBounds.DiagramBounds
open Construction PriceBounds Schanuel.ThermalPrice FullRows

local instance : InterpolationSystem := recovery.sky

variable [Digit] [OriginalSpaceLaws] {k e ε : ℝ} {w : Regime}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ}
  (s : Seeds I M w ε) {n : ℕ}

/-- The sampling input to the grouped estimates. The root hypothesis
is on the arithmetic matrices before specialization. -/
def realize_tate (v : WindowCalendar w k e) (r : ℕ)
    (b : (fest I M).Cast) (hb : b.n = r + 3) (φ : Phases n)
    (power : s.ℓ.S true = k ^ e)
    (move : ScaledContinuity a.c s.ℓ s.σ s.g s.d s.q s.J s.t)
    (fixed : ScaledContinuity a.c s.ℓ' s.σ' s.g' s.d' s.q' s.J' s.t')
    (gates : ∀ z i, s.g' b.n z i ∈ Set.range (renameGate cuspSlot)) :
    s.Realized b (a.priceBoard v r).board.P n :=
  realize a s v r b hb φ power move fixed
    (private_of_tate s.ℓ' s.σ' s.g' I b.n gates)

end
end SectionConjecture.LogBound.BoundaryCosts.Physical
