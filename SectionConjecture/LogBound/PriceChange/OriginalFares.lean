import SectionConjecture.LogBound.PriceChange.BeltOffsets
import SectionConjecture.LogBound.PriceChange.TerminalOffsets

/-!
# Original fares on the two lists at a label

Trchoice 34–107 and 371–425. Take the gate envelopes on the two
physical lists. Later replicas may reorder and repeat their rows.
The price at each place depends only on the range of their envelopes,
including in the empty case.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

local instance originalFaresSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid Topology

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

namespace BeltRows
open Arith

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η : ℝ} {v : Moving ι k J α} {A : Type} [Fintype A]

/-- The gate fares indexed in physical order on a single list. -/
def pointFares (x : A → HRead v) (i : A) (b : Option Nat.Primes) : ℝ :=
  (factors v.prep.pile : ℝ) *
    Finset.univ.fold max 0 fun z => ((x i).moving.r z).gateFare.2.envelope.choose b

/-- The scalar fare is constant on a list. Its range can be empty. -/
def seedFares (s : Program k η J α) (A : Type) (_i : A) (b : Option Nat.Primes) : ℝ :=
  (factors s.prep.pile : ℝ) * (s.P.fare s.o s.d).2.envelope.choose b

private theorem folded_le {A' : Type} [Fintype A'] {f : A → ℝ} {g : A' → ℝ}
    (incl : Set.range f ⊆ Set.range g) :
    Finset.univ.fold max 0 f ≤ Finset.univ.fold max 0 g := by
  refine (Finset.fold_max_le _).mpr ⟨(Finset.le_fold_max _).mpr (.inl le_rfl), fun i _ => ?_⟩
  obtain ⟨j, hj⟩ := incl (Set.mem_range_self i)
  exact (Finset.le_fold_max _).mpr (.inr ⟨j, Finset.mem_univ _, hj.ge⟩)

/-- The two sums agree term by term. No comparison of infinite sums
along the length of a replica is required. -/
theorem original_offset {A' : Type} [Fintype A']
    {f : A → Option Nat.Primes → ℝ} {g : A' → Option Nat.Primes → ℝ}
    (eq : Set.range f = Set.range g) :
    (∑' b, Finset.univ.fold max 0 fun i => f i b) =
      ∑' b, Finset.univ.fold max 0 fun i => g i b := by
  refine tsum_congr fun b => ?_
  have at_b : Set.range (fun i => f i b) = Set.range (fun i => g i b) := by
    simpa only [← Set.range_comp, Function.comp_def] using
      congrArg (Set.image (fun p : Option Nat.Primes → ℝ => p b)) eq
  exact le_antisymm (folded_le at_b.le) (folded_le at_b.ge)

/-- Any surjection from the issued list onto the original indices works. -/
theorem original_range {X I J : Type} (f : I → X) (g : J → X) (index : I → J)
    (onto : Function.Surjective index) (eq : ∀ i, f i = g (index i)) :
    Set.range f = Set.range g := by
  rw [show f = g ∘ index from funext eq, Set.range_comp, onto.range_eq, Set.image_univ]

end BeltRows
end SeedEstimates.ArchSlice

namespace TorusSelection.Coverage.HReading

open SeedEstimates SeedEstimates.ArchSlice PriceChange.TerminalBudget

/-- Both physical lists, their common pair of programs and the frame
of the terminal ramp. Fixed before the replica length is drawn. -/
structure OriginalFares (κ : ℝ) where
  B : Type
  [finiteB : Fintype B]
  ι : B → Type
  [finiteI : ∀ z, Finite (ι z)]
  J : ℝ
  α : ℝ
  η : ℝ
  moving : Moving ι κ J α
  scalar : Program κ η J α
  marks : Bool → Type
  [finiteMarks : ∀ j, Fintype (marks j)]
  rows : ∀ j, marks j → HRead moving
  N : ℕ
  [pos : NeZero N]
  frame : Type
  [fin : Fintype frame]

attribute [instance] OriginalFares.finiteB OriginalFares.finiteI OriginalFares.finiteMarks
  OriginalFares.pos OriginalFares.fin

namespace OriginalFares

variable {κ : ℝ} (p : OriginalFares κ)

/-- The larger wire offset of the two original lists. -/
def first : ℝ := max (BeltRows.wireOffset (p.rows false)) (BeltRows.wireOffset (p.rows true))

/-- The scalar payments of both original lists. -/
def second : ℝ :=
  max (BeltRows.scalarOffset p.scalar (p.marks false)) (BeltRows.scalarOffset p.scalar (p.marks true))

/-- Only the leading list uses a terminal frame. -/
def third : ℝ := max 0 (frameBound p.N p.frame)

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {J α η : ℝ} {v : Moving ι κ J α} {A : Type} [Fintype A]

/-- Equality of the two sets of unscaled local fares suffices. -/
def Listed (j : Bool) (x : A → HRead v) (s : Program κ η J α) : Prop :=
  Set.range (BeltRows.pointFares x) = Set.range (BeltRows.pointFares (p.rows j)) ∧
  Set.range (BeltRows.seedFares s A) = Set.range (BeltRows.seedFares p.scalar (p.marks j))

/-- Use the same constants on every issued replica of the physical lists. -/
theorem offsets {j : Bool} {x : A → HRead v} {s : Program κ η J α} (h : p.Listed j x s) :
    BeltRows.wireOffset x ≤ p.first ∧ BeltRows.scalarOffset s A ≤ p.second := by
  have h₁ : BeltRows.wireOffset x = BeltRows.wireOffset (p.rows j) :=
    BeltRows.original_offset h.1
  have h₂ : BeltRows.scalarOffset s A = BeltRows.scalarOffset p.scalar (p.marks j) :=
    BeltRows.original_offset h.2
  rw [h₁, h₂]
  cases j
  · exact ⟨le_max_left .., le_max_left ..⟩
  · exact ⟨le_max_right .., le_max_right ..⟩

end OriginalFares
end TorusSelection.Coverage.HReading
end
end SectionConjecture.LogBound
