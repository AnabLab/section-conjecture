import SectionConjecture.LogBound.PriceChange.GridSource
import SectionConjecture.LogBound.PriceChange.ResetSource

/-!
# Weight and addresses on the nominated grid

Trchoice 371–425. Keep the reset prices and actions when rounding.
The common pair design and the physical window count determine
the invoice at the original signal.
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

local instance resetInvoiceSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetInvoiceRecentering : GlobalRecentering := GlobalRecentering.holds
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
    (input : ∀ j, s.ResetDigits j) {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (p : ℕ) [Fact p.Prime] (hσ : 0 < σ)

local notation "src₀" => Subtype.val (s.resetSource input perm hn he)
local notation "lift₀" => (fun j => Prod.fst (Plant.Readings.entry Γ m i j))
local notation "δ₀" => gridMargin k (σ / 4) (σ / 2) 0 r

set_option maxHeartbeats 400000 in
/-- Round the two expressions of the reset panel at the issued grid margin. -/
def resetGridSource :=
  (src₀).roundedAt
    (Panel.marked_sealed_left (g := s.group) (endpoint := s.endpoint) X lift₀
      (s.resetPanel input) perm hn s.hξ s.p.close he)
    (Panel.marked_sealed_right (g := s.group) (endpoint := s.endpoint) X lift₀
      (s.resetPanel input) perm hn s.hξ s.p.close he)
    (Panel.marked_clip (g := s.group) (endpoint := s.endpoint) X lift₀
      (s.resetPanel input) perm hn s.hξ s.p.close he)
    p (gridMargin_half hσ a.c.large 0 r).1 (by positivity)
    (gridMargin_half hσ a.c.large 0 r).2.1

local notation "grid₀" => resetGridSource s input perm hn he p hσ

/-- Both maps include the discarded lifts. -/
theorem resetGridSource_order :
    (grid₀).e = perm ∧ (grid₀).lift = (fun j => (Plant.Readings.entry Γ m i j).1) :=
  ⟨rfl, rfl⟩

local notation "old₀" => gridSource s perm hn he p hσ

set_option maxHeartbeats 400000 in
/-- The rounded expressions have the same weight for every window count.
The operands themselves are computed from the respective panels. -/
theorem resetGridSource_weight (W : ℝ) :
    Output.Family.weight (grid₀).u (grid₀).v W =
      Output.Family.weight (old₀).u (old₀).v W := by
  have h := (s.resetSource input perm hn he).property.2.2.trans (s.source perm hn he).property.2.2.symm
  have equal := congrArg (fun t : Σ α : Type, Term α × Term α =>
    Output.Family.weight t.2.1 t.2.2 W) h
  change Output.Family.weight (alignTerm p δ₀ (src₀).u) (alignTerm p δ₀ (src₀).v) W =
    Output.Family.weight (alignTerm p δ₀ (s.source perm hn he).val.u)
      (alignTerm p δ₀ (s.source perm hn he).val.v) W
  rw [alignTerm_weight, alignTerm_weight]
  exact equal

variable {Y : Type} [Fintype Y] (F : FibreTable h d Y)
    (delay : ℕ → ℕ) {k₀ : ℝ} (hk : 1 < k₀) (scale : k₀ = k)
    (b : ℕ) (y : Y) (hd : s.design = (F.five i.1 y).reading i.2)

local notation "table₀" => F.terms delay hk

include scale hd in
set_option maxHeartbeats 400000 in
/-- The two weight equalities on the original grid for `samples_window`. -/
theorem resetGridSource_invoice {W : ℕ}
    (marks : ((table₀).marks r i.1 y : ℕ) = count Γ m i)
    (length : ((table₀).marks r i.1 y : ℕ) * W = N') :
    let ρ := PeriodBounds.signal k r
    let D := (F.five i.1 y).reading i.2
    let f := alignTerm p δ₀ (D.pair.term ρ false)
    let g := alignTerm p δ₀ (D.pair.term ρ true)
    let q := ((((table₀).rows b r i.1 y i.2 : ℕ) * W : ℕ) : ℝ)
    Output.Family.weight f g s.group.P = Output.Family.weight (grid₀).u (grid₀).v s.group.P ∧
      q = Output.Family.weight f g s.group.P := by
  dsimp only
  rw [s.resetGridSource_weight input perm hn he p hσ]
  exact s.gridSource_invoice perm hn he p hσ F delay hk scale b y hd marks length

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
