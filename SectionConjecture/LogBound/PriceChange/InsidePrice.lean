import SectionConjecture.LogBound.PriceChange.PhysicalInside
import SectionConjecture.LogBound.PriceChange.ChartBanks

/-!
# The internal bank of an installed H row

Trmean 190–202. Both orientations keep exactly their moving
and scalar leaves. Pay those leaves at any positive depths
that leave the two cusp depths fixed.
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

local instance insideSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance insideRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable (d₁ : ChartRoute v i Y K o)

open OperandCosts
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable (l : ℕ) (u : s.Terminal Y K l) {N' : ℕ} (perm : Fin N' ≃ Fin N)
    (last : GrowthBudget K d₁.p) (S : Y → ℝ)

/-- Delete the terminal units and charge only the two preparations. -/
def inside : Inside (s.chartBanks d₁ l u perm last) :=
  physicalInside (g := s.group) (p := fun j => (s.panel j).f)
      (j := fun j => (s.panel j).j) (fun j => (s.panel j).charts) s.hs perm (s.day l)
      d₁.φ d₁.S (s.chartPrice d₁ l last) d₁.slot d₁.wind d₁.shift
      (fun a => s.chartBlocks d₁ l u (labels s.group perm a).1) S (s.chartPrice d₁ l 0)

theorem inside_pit (hx : S d₁.x = d₁.S d₁.x) (hy : S d₁.y = d₁.S d₁.y) :
    (s.chartPrice d₁ l 0).pit S = (s.chartPrice d₁ l 0).pit d₁.S := by
  unfold chartPrice
  refine GroupBudget.internal_pit _ _ d₁.x d₁.y ?_ ?_ hx hy
  · exact fun j => GroupBudget.rename_one_axis _ (Function.Embedding.refl Y) _
      (d₁.hx j) ((v.pairAt i j).chartBudget_axis (d₁.q j) d₁.φ s.b.n (τ l))
  · exact fun j => GroupBudget.rename_one_axis _ _ _ (d₁.hy j)
      ((v.pairAt i j).scalarBudget_axis d₁.φ s.b.n (τ l))

set_option maxHeartbeats 400000 in
/-- The internal motion is independent of the terminal actions.
Use identity units in the payment proof. -/
theorem inside_motion (j : Fin (count Γ m i)) :
    ∀ b, (s.chartPrice d₁ l 0).Carries ((s.chartBlocks d₁ l u j).moving b) := by
  have paid := s.chartBlocks_paid d₁ l (fun _ => 1) 0 (fun _ => GrowthBudget.carries_one _)
    j 0
  exact paid.motion

set_option maxHeartbeats 400000 in
/-- The internal copy can be priced on the same event before any
terminal unit, including when its depth choices depend on the day. -/
theorem inside_paid {E : Envelope}
    (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ ≤ E.F) :
    ∀ᶠ l in U, ∀ (u : s.Terminal Y K l) (last : GrowthBudget K d₁.p) (S : Y → ℝ),
      (∀ t, 0 < S t) → S d₁.x = d₁.S d₁.x → S d₁.y = d₁.S d₁.y →
      (s.inside d₁ l u perm last S).Paid a.c.large (τ l) r E := by
  have h := s.chart_pit d₁ (H := E.F) (E := 0) (by rwa [add_zero])
  filter_upwards [h] with l hl
  intro u last S hS hx hy
  refine physicalInside_paid (g := s.group) (p := fun j => (s.panel j).f)
      (j := fun j => (s.panel j).j) (fun j => (s.panel j).charts) s.hs perm (s.day l)
      d₁.φ d₁.S (s.chartPrice d₁ l last) d₁.slot d₁.wind d₁.shift
      (fun a => s.chartBlocks d₁ l u (labels s.group perm a).1) S (s.chartPrice d₁ l 0)
      a.c.large hS ?_ (fun a => s.inside_motion d₁ l u (labels s.group perm a).1)
  rw [s.inside_pit d₁ l S hx hy]
  exact hl 0 (by simp [GrowthBudget.pit])

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
