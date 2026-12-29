import SectionConjecture.LogBound.SeedEstimates.ReferenceWord

/-! The original page of the assigned H display. -/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Schanuel Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid M5 OrdinaryTree LeafSeat
open HodgeState Transport.PeriodCalibration
open MarkedCharts MovingGates ArchSlice ArchSlice.Wire.Letters RootedSweep
open scoped LaurentSeries Grid Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A page of this display, including the particular pattern, probe and
anchor used to issue it. The budget fixes the same finite block types as
the seats. Only the observation of the rows is allowed to vary. -/
structure AssignedPage where
  blocks : Type
  [finite : Fintype blocks]
  types : blocks → FI
  tags : blocks → ℕ → Type
  band : CentralBand
  scale : ℕ
  seats : Allocation a.cold.plan.tree types tags (fun _ : ℕ => band.preimage scale)
  index : ℕ
  raw : a.TicketDiagram (band.preimage scale)
  word : ReferenceWord a band scale seats index raw
  count : ℕ
  plan : Seating.Plan tags count
  J : ℝ
  ε : ℝ
  budget : Budget (cols types) count GridInputs.cap.width J
    (wireAmplitude (cols types) count J GridInputs.cap) ε
  probe : Probe (Band.regionWire (band.band scale) a.W).X
  height : ℝ
  branch : PrescribedBranch ℂ
  embedding : qbar →+* ℂ
  anchor : ArchSlice.Family (cols types) plan branch embedding

attribute [instance] AssignedPage.finite

variable {a}

namespace AssignedPage

variable (d₁ : AssignedPage a)

set_option quotPrecheck false in
local notation "root₁" =>
  SourceRecipe.page (d₁.band.preimage d₁.scale)
    (fun c => LeafSeat.page (d₁.seats c) d₁.index)
    (OrdinaryTree.recipe (Plan.tree a.cold.plan))

/-- The moving program before any new measurement. -/
def moving :=
  Moving.ofPage d₁.budget d₁.band d₁.scale a.W (root₁)
    d₁.plan d₁.word.pattern d₁.probe d₁.height d₁.anchor

/-- The probe is the specified probe of the assigned row. -/
theorem probe_eq : d₁.moving.q = d₁.probe := rfl

/-- Read the actual feeds and the ordered cyclic pattern of this word. -/
theorem sample_eq : d₁.moving.m =
    SamplePages.moving d₁.band d₁.scale a.W (root₁).blocks
      (d₁.word.pattern.pre (root₁).order) := rfl

/-- Retain the program as one dependent value. In particular, an
identification of ticket tables alone cannot establish this equation. -/
def Names {M : Type} [fm : Fintype M] {ι : M → Type} [∀ j, Finite (ι j)]
    {κ J₁ ε : ℝ} (v : Moving ι κ J₁ ε) : Prop :=
  M = d₁.blocks ∧ HEq fm d₁.finite ∧ HEq ι (cols d₁.types) ∧
  κ = ((d₁.scale ^ 2 : ℕ) : ℝ) ∧ J₁ = d₁.J ∧ ε = d₁.ε ∧ HEq v d₁.moving

theorem names_moving : d₁.Names d₁.moving :=
  ⟨rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl, HEq.rfl⟩

/-- Forget the probe and recover the installation test at that same word. -/
theorem installed : d₁.word.Installed d₁.moving :=
  ⟨d₁.count, d₁.plan, d₁.budget, d₁.probe, d₁.height, d₁.anchor, HEq.rfl⟩

variable {M : Type} [fm : Fintype M] {ι : M → Type} [∀ j, Finite (ι j)]
    {κ J₁ ε : ℝ} {v : Moving ι κ J₁ ε}

/-- Keep both the exact source product and the probe on every marked
reading. Neither changes with the branch or the new wires. -/
def OnRow (row : HRead v) : Prop :=
  HEq row.moving.q d₁.probe ∧
    HEq row.moving.m (SamplePages.moving d₁.band d₁.scale a.W (root₁).blocks
      (d₁.word.pattern.pre (root₁).order))

variable {d₁}

/-- The order of the letters and the pattern are those of the nominated
page on both issued lists, before making any observations. -/
theorem Names.on_row (same : d₁.Names v) (row : HRead v) : d₁.OnRow row := by
  obtain ⟨hM, hf, hi, hκ, hJ, hε, hv⟩ := same
  subst M
  have hfm := eq_of_heq hf
  subst fm
  have hi₁ := eq_of_heq hi
  subst ι
  subst κ J₁ ε
  have eq := eq_of_heq hv
  subst v
  exact ⟨HEq.rfl, HEq.rfl⟩

end AssignedPage
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
end
