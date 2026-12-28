import SectionConjecture.LogBound.PriceChange.ResetFits
import SectionConjecture.LogBound.PriceChange.CutbackBanks

/-!
# The reset banks at the preassigned cutback price

Trchoice §23.1, trmean 190–222 and trwindow 209–221. The scheduled reset is issued with the
price `cutbackPrice`, which uses the cutback multiplier of each scalar program and is fixed
before any sample (`reprice_resetBanks`). This price still pays every reset row, the moving
motion and both changed last gates, so the repriced reset banks fit on the same retained
days as `reset_fits`. This is the fitting half of the ordinary bank issued on retained days
(doubt 13, `packetsTask`); the ordinary test at issue-time offsets is
`ResetEntry.banks_paid_common`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance resetCutbackSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetCutbackRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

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

open Plant.Readings (count count_pos)
open WindowErrors Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open CostedLists PriceRows MarkedCatalogue Puiseux FullRows OperandSheets Groups

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

open LeafGates ArchOutput

variable (input : ∀ j, s.ResetDigits j) (b : ChartRoute v i Y K o)

local notation "pairs" => MarkedArray.pairAt v i

set_option maxHeartbeats 400000 in
/-- The preassigned cutback price pays every reset row: the paired motion on the nominated
digits, and both changed last gates through the terminal allowance. -/
theorem resetBlocks_cutback_paid (l : ℕ) (u : s.Terminal Y K l) (last : GrowthBudget K b.p)
    (carry : ∀ j, last.Carries (u j)) (j : Fin (count Γ m i)) (pp : Fin s.group.P) :
    ((s.resetBlocks input b l u j).row pp).Paid (s.cutbackPrice b l last) := by
  have hu : (s.cutbackPrice b l last).Carries (u j) :=
    (carry j).up (GroupBudget.last_le _ _ last)
  have h : ((s.resetBase input b l u j).row pp).Paid (s.cutbackPrice b l last) := by
    let p := pairs j
    let q := b.q j
    let t := p.scalar
    let g := p.moving.chartUnits η q s.b.n (τ l) (s.hm j)
    let g' := t.chartUnits s.b.n (τ l) (s.hm' j)
    refine Columns.Charts.pairedUnits_paid (s.resetPanel input j).charts s.hs (s.day l j)
      (Equiv.refl ((s.resetPanel input j).j.M (s.day l j))) (I := Y)
      (q.axis true) (q.axis false) (RingHom.id qbar) t.φ (Function.Embedding.refl _)
      (b.χ j) b.φ g g' (u j)
      (s := p.moving.chartBudget η q b.φ s.b.n (τ l))
      (s' := t.scalarBudget b.φ s.b.n (τ l) (t.P.cutback t.d))
      (b.he j) ((b.he' j).trans p.scalar_orders)
      (p.moving.chart_stored η q b.φ s.b.n (τ l) (b.covers j).1 (b.cover.inputs j) (s.hm j))
      (t.scalar_stored b.φ s.b.n (τ l) p.paths p.cusp p.fixed.field.cover
        (b.covers j).2 (s.hm' j)) ?_ hu pp
    exact GroupBudget.merge_le
      (fun j => ((pairs j).moving.chartBudget η (b.q j) b.φ s.b.n (τ l)).rename
        (Function.Embedding.refl _) b.p)
      (fun j => let t := (pairs j).scalar
        (t.scalarBudget b.φ s.b.n (τ l) (t.P.cutback t.d)).rename (b.χ j) b.p) last j
  refine ⟨h.motion, fun dir => ?_⟩
  let p := s.resetPanel input j
  let c := s.group.v j
  let t := s.day l j
  exact FixedPorts.resetLast_carries c.X.toReg p.j.M.toReg c.Y.toReg t (s.group.P * c.w.m t)
    ⟨(ampR p.j.X s.p.q).toReg, ((p.charts.code s.hs).bank t).W.gen.portLayout,
      p.charts.leg s.hs t⟩ (s.resetChange input j t) (u j) hu dir

variable {N' : ℕ} (perm : Fin N' ≃ Fin N)

set_option maxHeartbeats 400000 in
/-- **The repriced reset banks fit.** On the retained days of `reset_fits`, for every terminal
unit and allowance at the selected day, the reset banks at the preassigned cutback price fit
with the same margin and envelope. These are the banks read by the scheduled reset
(`Framed.scheduled_reset_sources`). -/
theorem reset_cutback_fits {B₀ : Envelope} {R₀ M₀ : ℝ} (hn : 0 < N')
    (hl : ((s.p.design s.pick).pair.letters : ℝ) + 2 ≤ B₀.F) (ht : s.p.T ≤ B₀.F)
    (hm : (s.p.design s.pick).pair.scoreBound + M₀ ≤ B₀.F)
    (hD : 8 * s.dimension + 2 ≤ B₀.F)
    (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + R₀ ≤ B₀.F) :
    ∀ᶠ l in U, ∀ (u : s.Terminal Y K l) (last : GrowthBudget K b.p),
      VolumeComparison.tick (τ l) * (5 * last.pit b.S) ≤ PeriodBounds.signal k r * R₀ →
      (∀ j, last.Carries (u j)) →
      ((s.resetBanks input b l u perm last).reprice (s.cutbackPrice b l last)).Fits
        a.c.large (τ l) r M₀ B₀ := by
  filter_upwards [s.reset_fits input b perm hn hl ht hm hD allow] with l fit
  intro u last bound pay
  exact (fit u last bound pay).reprice (s.cutbackPrice_le b l last)
    (fun f => s.resetBlocks_cutback_paid input b l u last pay _ (labels s.group perm f).2)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
