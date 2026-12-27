import SectionConjecture.LogBound.OperandCosts.Reprice
import SectionConjecture.LogBound.PriceChange.ArithmeticPrice

/-!
# Physical banks paid at the arithmetic scalar cutback

Trchoice §23.1 and trmean 190–222. Give the installed bank the
price prescribed before sampling. The calibrated pole estimate
bounds this charge at the same depths and the cutback storage
certificates pay for the original units in the original order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit VolumeComparison Puiseux
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction JointPlan BoundaryCosts Schanuel.ThermalPrice PriceChange
open Flags.PhaseTests BoundaryCosts.Physical PassiveWindows
open CostedLists PriceRows MarkedCatalogue OperandSheets LeafPlacement LeafTemplates
open scoped Grid Alphabet Classical

local instance cutbackBanksSky : InterpolationSystem := recovery.sky
local instance cutbackBanksRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}
    (d₁ : ChartRoute v i Y K o) (l : ℕ) (u : s.Terminal Y K l)
    {N' : ℕ} (perm : Fin N' ≃ Fin N) (last : GrowthBudget K d₁.p)

/-- Retain the same field, variables, ports, windows and both terminal actions. -/
def cutbackBanks : Banks s.design N' o :=
  (s.chartBanks d₁ l u perm last).reprice (s.cutbackPrice d₁ l last)

set_option maxHeartbeats 400000 in
/-- A single event works for every terminal unit and allowance at the
selected day. The arithmetic price pays each row at its assigned window. -/
theorem cutback_fits {B₀ : Envelope} {R₀ M₀ : ℝ} (hn : 0 < N')
    (hl : ((s.p.design s.pick).pair.letters : ℝ) + 2 ≤ B₀.F) (ht : s.p.T ≤ B₀.F)
    (hm : (s.p.design s.pick).pair.scoreBound + M₀ ≤ B₀.F)
    (hD : 8 * s.dimension + 2 ≤ B₀.F)
    (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + R₀ ≤ B₀.F) :
    ∀ᶠ l in U, ∀ (u : s.Terminal Y K l) (last : GrowthBudget K d₁.p),
      VolumeComparison.tick (τ l) * (5 * last.pit d₁.S) ≤ PeriodBounds.signal k r * R₀ →
      (∀ j, last.Carries (u j)) →
      (s.cutbackBanks d₁ l u perm last).Fits a.c.large (τ l) r M₀ B₀ := by
  filter_upwards [s.chart_fits d₁ perm hn hl ht hm hD allow] with l fit
  intro u last bound pay
  exact (fit u last bound pay).reprice (s.cutbackPrice_le d₁ l last)
    (fun a => s.chartBlocks_cutback_paid d₁ l last u pay _ (labels s.group perm a).2)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
