import SectionConjecture.LogBound.PriceChange.BankUnits
import SectionConjecture.LogBound.PriceChange.ArrayField
import SectionConjecture.LogBound.PriceChange.ArrayPit
import SectionConjecture.LogBound.PriceChange.Installation

/-!
# Routing the variables of the two preparations

Trmean 190–222. Record the two distinguished pole coordinates
and the embedding used to evaluate all the blocks.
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

local instance routingSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance routingRecentering : GlobalRecentering := GlobalRecentering.holds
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

/-- Number field and embedding of the physical variables of a
marked group. Only the two cusp slots contribute to the pole sum. -/
structure Routing (v : MarkedArray a ι w η J α e G M entry)
    (i : Request h d × Test) (Y K : Type) [Field K] [NumberField K] (o : ℕ) where
  φ : K →+* qbar
  cover : v.FieldCover i φ
  p : Y → ℕ+
  ψ : ∀ j, (v.pairAt i j).moving.Variables ↪ Y
  χ : Fin (count Γ m i) → Bool ↪ Y
  he : ∀ j, p ∘ ψ j = (v.pairAt i j).moving.commonOrders
  he' : ∀ j, p ∘ χ j = (v.pairAt i j).scalar.ℓ.e
  S : Y → ℝ
  depth : ∀ y, 0 < S y
  x : Y
  y : Y
  hx : ∀ j, ψ j (.inl false) = x
  hy : ∀ j, χ j false = y
  hr : ∀ j, (v.pairAt i j).moving.commonDepths (.inl false) /
    ((v.pairAt i j).moving.commonOrders (.inl false) : ℕ) = S x / (p x : ℕ)
  hr' : ∀ j, (v.pairAt i j).scalar.ℓ.S false /
    ((v.pairAt i j).scalar.ℓ.e false : ℕ) = S y / (p y : ℕ)
  slot : Y ↪ Fin o
  wind : Y → ℕ+
  shift : Y → Circle

variable (d₁ : Routing v i Y K o)

omit [Fintype Y] [Nonempty Γ] in
theorem Routing.covers (j : Fin (count Γ m i)) :
    (↑(v.pairAt i j).moving.routeTest ⊆ Set.range d₁.φ) ∧
    (↑(v.pairAt i j).scalar.o.2.1 ⊆ Set.range d₁.φ) := by
  have h : ↑((v.pairAt i j).moving.routeTest ∪ (v.pairAt i j).scalar.o.2.1 : Finset qbar) ⊆
      Set.range d₁.φ :=
    fun _ hx => d₁.cover.program (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)
  exact ⟨fun _ hx => h (Finset.mem_union_left _ hx),
    fun _ hx => h (Finset.mem_union_right _ hx)⟩

abbrev day (l : ℕ) (j : Fin (count Γ m i)) : (s.group.v j).ι := τ l

/-- Terminal units of every marking on the selected day. -/
abbrev Terminal (Y K : Type) [Field K] (l : ℕ) :=
  ∀ j : Fin (count Γ m i), Columns.Charts.Units.TerminalUnit (s.panel j).j (s.day l j) Y K

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
