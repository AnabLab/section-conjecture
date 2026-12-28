import SectionConjecture.LogBound.PriceChange.InstalledInvoice
import SectionConjecture.LogBound.PassiveWindows.RoundedSource
import SectionConjecture.LogBound.PriceChange.GridTerms
import SectionConjecture.LogBound.PriceChange.PanelWindows

/-!
# Reading the issued grid on the physical source

Trchoice 371–425 and trmean 37–109. Reserve half the allowance for
rounding, retain the exact compiled program and charge both signed
orders at the unrounded row and window counts.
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

local instance gridSourceSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance sourceGridRecentering : GlobalRecentering := GlobalRecentering.holds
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

set_option maxHeartbeats 400000 in
/-- Install exactly the two expressions appearing in the arithmetic
grid observations. Only the clipping radii and shifts change. -/
def gridSource :=
  (src₀).roundedAt
    (Panel.marked_sealed_left (g := s.group) (endpoint := s.endpoint) X lift₀
      s.panel perm hn s.hξ s.p.close he)
    (Panel.marked_sealed_right (g := s.group) (endpoint := s.endpoint) X lift₀
      s.panel perm hn s.hξ s.p.close he)
    (Panel.marked_clip (g := s.group) (endpoint := s.endpoint) X lift₀
      s.panel perm hn s.hξ s.p.close he)
    p (gridMargin_half hσ a.c.large 0 r).1 (by positivity)
    (gridMargin_half hσ a.c.large 0 r).2.1

local notation "grid₀" => gridSource s perm hn he p hσ

/-- No change in either address map, including on discarded lifts. -/
theorem gridSource_order :
    (grid₀).e = perm ∧ ∀ j, (grid₀).lift j = (Plant.Readings.entry Γ m i j).1 :=
  ⟨rfl, fun _ => rfl⟩

/-- Both sample readings of the actual grid have trivial transfer. -/
theorem gridSource_transfer (j : Fin s.group.m) (l : (s.group.v j).ι) :
    ((grid₀).a j).Q.mat l = 1 := rfl

variable {Y : Type} [Fintype Y] (F : FibreTable h d Y)
    (delay : ℕ → ℕ) {k₀ : ℝ} (hk : 1 < k₀) (scale : k₀ = k)
    (b : ℕ) (y : Y) (hd : s.design = (F.five i.1 y).reading i.2)

local notation "table₀" => F.terms delay hk

include scale hd in
/-- At a stable raw index, the grid at both places still has the
recorded price. This supplies the prices in `original_trials`. -/
theorem gridSource_invoice {W : ℕ}
    (marks : ((table₀).marks r i.1 y : ℕ) = count Γ m i)
    (length : ((table₀).marks r i.1 y : ℕ) * W = N') :
    let ρ := PeriodBounds.signal k r
    let D := (F.five i.1 y).reading i.2
    let f := alignTerm p δ₀ (D.pair.term ρ false)
    let g := alignTerm p δ₀ (D.pair.term ρ true)
    let q := ((((table₀).rows b r i.1 y i.2 : ℕ) * W : ℕ) : ℝ)
    Output.Family.weight f g s.group.P = Output.Family.weight (grid₀).u (grid₀).v s.group.P ∧
      q = Output.Family.weight f g s.group.P := by
  have inv := s.fibre_invoice F delay hk scale b y hd perm hn he marks length
  dsimp only
  change Output.Family.weight _ _ _ =
    Output.Family.weight (alignTerm p δ₀ (src₀).u) (alignTerm p δ₀ (src₀).v) s.group.P ∧ _
  rw [alignTerm_weight, alignTerm_weight]
  exact ⟨inv.2.1, inv.2.2.1⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
