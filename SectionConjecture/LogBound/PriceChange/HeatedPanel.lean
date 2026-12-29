import SectionConjecture.LogBound.PriceChange.GridSource
import SectionConjecture.LogBound.PriceChange.PhysicalPrep
import SectionConjecture.LogBound.ScanReading.HeatedProgram

/-!
# On the calendar of the very same installed panel

Trmean 239–253 and trchoice 371–425. Both orders use the one
thermal bank of the panel. The charge is on the raw day and the
two complex compiled expressions include the rounded floors.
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

local instance heatedPanelSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance heatedPanelRecentering : GlobalRecentering := GlobalRecentering.holds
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

open OperandLetters PriceRows

variable {σ : ℝ} (s : Installation v i r n N X (σ / 4) ξ)
    {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (p : ℕ) [Fact p.Prime] (hσ : 0 < σ)

local notation "src₀" => Subtype.val (s.source perm hn he)
local notation "lift₀" => (fun j => Prod.fst (Plant.Readings.entry Γ m i j))
local notation "δ₀" => gridMargin k (σ / 4) (σ / 2) 0 r

local notation "grid₀" => gridSource s perm hn he p hσ

private theorem raw_days {V : Ultrafilter ℕ} {pred : ℕ → Prop} (eq : V = U.map τ)
    (h : ∀ᶠ l in U.toFilter, pred (τ l)) : ∀ᶠ i in V.toFilter, pred i := by
  subst V
  exact ThermalSamples.days.mpr h

set_option maxHeartbeats 400000 in
/-- The label capacities and the gate bounds of the installed cast
apply verbatim after the grid rounding. -/
private theorem grid_calendar {N₀ : ℝ} (one : 1 ≤ N₀)
    (hl : ((s.p.design s.pick).pair.letters : ℝ) + 2 ≤ N₀) (ht : s.p.T ≤ N₀)
    (j : Fin s.group.m) :
    letI : ∀ l : ℕ, NeZero ((s.group.v j).w.m l) := (s.group.v j).w.wide
    ((grid₀).a j).A.OnCalendar a.c.large r s.dimension N₀ s.p.K := by
  let _ : ∀ l : ℕ, NeZero ((s.group.v j).w.m l) := (s.group.v j).w.wide
  refine ⟨fun i => congrFun a.c.tick i, ?_,
    fun i => ⟨_, (s.panel j).charts.plain_leg s.hs i⟩, (s.panel j).bounds.gates⟩
  have heat := s.bank_bounds (B₀ := ⟨N₀, 0, 0, one, le_rfl⟩) hl ht
  refine raw_days a.filter ?_
  exact heat.mono fun l hh => hh j

local notation "list₀" => PassiveWindows.programs (MarkedSource.a grid₀) perm

set_option maxHeartbeats 400000 in
/-- One estimate for both orders, all slots and all strikes up to
the chosen cutoff, on the signed list of the installed grid. -/
theorem grid_heated {N₀ : ℝ} (one : 1 ≤ N₀)
    (hl : ((s.p.design s.pick).pair.letters : ℝ) + 2 ≤ N₀) (ht : s.p.T ≤ N₀)
    (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ f, ∀ q : ℝ, |q| ≤ C →
      (list₀ f).forward.HeatedAt a.c.large r s.dimension N₀ L (PeriodBounds.signal k r * q) ∧
      (list₀ f).backward.HeatedAt a.c.large r s.dimension N₀ L (PeriodBounds.signal k r * q) := by
  refine eventually_all.mpr fun f => ?_
  let u := PassiveWindows.labels s.group perm f
  let q := ((grid₀).a u.1).program
  let _ : ∀ l : ℕ, NeZero ((s.group.v u.1).w.m l) := (s.group.v u.1).w.wide
  have h := s.grid_calendar perm hn he p hσ one hl ht u.1
  exact h.both u.2 q.T (q.Q u.2) C

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
