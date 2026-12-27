import SectionConjecture.LogBound.PriceChange.ChartBudget
import SectionConjecture.LogBound.PriceChange.Routing

/-!
# Sharing coordinates of a physical bank

Trsync 35–49 and trchoice 6–23. The two cusps are fixed over a
test. Each moving wire has its own embedding, allowing the same
ordinary arguments across different wires of the same preparation.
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

local instance wireSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance wireRecentering : GlobalRecentering := GlobalRecentering.holds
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

/-- A common order, radius and grid map, with just the slots
of one wire at a time required to embed. -/
structure ChartRoute (v : MarkedArray a ι w η J α e G M entry)
    (i : Request h d × Test) (Y K : Type) [Field K] [NumberField K] (o : ℕ) where
  φ : K →+* qbar
  cover : v.FieldCover i φ
  p : Y → ℕ+
  S : Y → ℝ
  depth : ∀ y, 0 < S y
  q : ∀ j, (v.pairAt i j).moving.Chart Y
  χ : Fin (count Γ m i) → Bool ↪ Y
  he : ∀ j, p = (q j).e
  hd : ∀ j, S = (q j).S
  he' : ∀ j, p ∘ χ j = (v.pairAt i j).scalar.ℓ.e
  hd' : ∀ j, S ∘ χ j = (v.pairAt i j).scalar.ℓ.S
  x : Y
  y : Y
  hx : ∀ j, (q j).axis false = x
  hy : ∀ j, χ j false = y
  slot : Y ↪ Fin o
  wind : Y → ℕ+
  shift : Y → Circle

variable (d₁ : ChartRoute v i Y K o)

omit [Fintype Y] [Nonempty Γ] in
theorem ChartRoute.covers (j : Fin (count Γ m i)) :
    (↑(v.pairAt i j).moving.routeTest ⊆ Set.range d₁.φ) ∧
    (↑(v.pairAt i j).scalar.o.2.1 ⊆ Set.range d₁.φ) := by
  have h : ↑((v.pairAt i j).moving.routeTest ∪ (v.pairAt i j).scalar.o.2.1 : Finset qbar) ⊆
      Set.range d₁.φ :=
    fun _ hx => d₁.cover.program (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)
  exact ⟨fun _ hx => h (Finset.mem_union_left _ hx),
    fun _ hx => h (Finset.mem_union_right _ hx)⟩

abbrev chartPrice (l : ℕ) (last : GrowthBudget K d₁.p) : GrowthBudget K d₁.p :=
  GroupBudget.price
    (fun j => ((v.pairAt i j).chartBudget (d₁.q j) d₁.φ s.b.n (τ l)).rename
      (Function.Embedding.refl _) d₁.p)
    (fun j => ((v.pairAt i j).scalarBudget d₁.φ s.b.n (τ l)).rename (d₁.χ j) d₁.p) last

set_option maxHeartbeats 400000 in
/-- The two cusp charges are uniform in the number of markings.
Other coordinates may be shared or independent. -/
theorem chart_pit {E H : ℝ}
    (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + E ≤ H) :
    ∀ᶠ l in U, ∀ last : GrowthBudget K d₁.p,
      VolumeComparison.tick (τ l) * (5 * last.pit d₁.S) ≤ PeriodBounds.signal k r * E →
      VolumeComparison.tick (τ l) * (5 * (s.chartPrice d₁ l last).pit d₁.S) ≤
        PeriodBounds.signal k r * H := by
  have retain {P : ℕ → Prop} (hp : ∀ᶠ b in a.c.pod.b.U, P b) : ∀ᶠ l in U, P (τ l) := by
    rw [a.filter] at hp
    exact ThermalSamples.days.mp hp
  have pair := eventually_all.mpr fun j =>
    ((v.pairAt i j).chartBudget_pit (d₁.q j) d₁.φ s.b.n s.hb).and
      ((v.pairAt i j).scalar_pit d₁.φ s.b.n s.hb)
  let : Nonempty (Fin (count Γ m i)) := ⟨⟨0, count_pos Γ m i⟩⟩
  filter_upwards [retain pair] with l hl
  intro last hlast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left allow s.hs.le)
  unfold chartPrice
  refine GroupBudget.pit _ _ last d₁.x d₁.y ?_ ?_ ?_ ?_ hlast d₁.depth
  · exact fun j => GroupBudget.rename_one_axis _ (Function.Embedding.refl Y) _
      (d₁.hx j) ((v.pairAt i j).chartBudget_axis (d₁.q j) d₁.φ s.b.n (τ l))
  · exact fun j => GroupBudget.rename_one_axis _ _ _ (d₁.hy j)
      ((v.pairAt i j).scalarBudget_axis d₁.φ s.b.n (τ l))
  · intro j
    rw [GroupBudget.pit_rename _ (Function.Embedding.refl Y) (d₁.he j) (d₁.hd j)]
    refine (hl j).1.trans_eq ?_
    rw [← s.hm j, gateAllowance_menu]
    ring
  · intro j
    rw [GroupBudget.pit_rename _ _ ((d₁.he' j).trans (v.pairAt i j).scalar_orders) (d₁.hd' j)]
    refine (hl j).2.trans_eq ?_
    rw [← s.hm' j, gateAllowance_menu]
    ring

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
