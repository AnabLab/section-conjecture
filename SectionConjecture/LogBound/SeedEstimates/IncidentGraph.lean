import SectionConjecture.LogBound.SeedEstimates.FrameIncidence

/-!
# Compiling from the two ends of every incidence

Trmark 194–211, 299–318. The matrices on a ticket have coefficients
in the finite ring. Even two occurrences of the same subplan may be
read in different frames. Their comparisons are made at those occurrences.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5 OrdinaryTree LeafSeat Transport
open scoped LaurentSeries Grid Alphabet

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ} {i : FI}
    {X : P → PointComparison i}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ i}

universe v

/-- Read the finite relation using the actual incident matrices. -/
def Plan.incidentGraph (p : Plan φ i X F) (L : Region) {Λ : Type v} (data : Λ → PairedData) :
    p.EdgeWords L → ∀ (node : p.tree.Code → Λ),
      (∀ l, FiniteDiagram (data (node l)) (Band.regionWire L (p.tree.input l).1)) →
      FiniteDiagram ((p.tree.compile node).stdWire L data) (Band.regionWire L i) := by
  induction p with
  | fuel s => exact fun _ _ leaf => leaf ()
  | @plus i j _ _ _ _ a b left right =>
    intro z node leaf
    exact (left z.1 (node ∘ Sum.inl) (fun l => leaf (.inl l))).sum
      (right z.2 (node ∘ Sum.inr) (fun l => leaf (.inr l))) (joinBands L i j) (joinBands_onto L i j)
  | @map i j _ _ _ a f hf rank child =>
    intro z node leaf
    exact (child z.1 node leaf).row (C := Band.regionWire L j)
      (cop z.2)
  | @comap i j _ _ _ a f hf rank child =>
    intro z node leaf
    exact (child z.1 node leaf).col (C := Band.regionWire L i)
      (cop z.2)

/-- The comparison at the two ends of each arrow suffices to identify
the entire relation. In particular no reduced kernel or image is needed. -/
theorem Plan.incidentGraph_eq (p : Plan φ i X F) (L : Region) {Λ : Type v} (data : Λ → PairedData)
    (node : p.tree.Code → Λ)
    (leaf : ∀ l, FiniteDiagram (data (node l)) (Band.regionWire L (p.tree.input l).1)) :
    p.incidentGraph L data (p.integralWords L) node leaf = p.integralGraph L data node leaf := by
  induction p with
  | fuel => rfl
  | @plus i j _ _ _ _ a b left right =>
    exact congrArg₂ (fun u v => FiniteDiagram.sum u v (B := Band.regionWire L i)
        (D := Band.regionWire L j) (E := Band.regionWire L (FI.of (i.α ⊕ j.α)))
        (joinBands L i j) (joinBands_onto L i j))
      (left (node ∘ Sum.inl) (fun l => leaf (.inl l)))
      (right (node ∘ Sum.inr) (fun l => leaf (.inr l)))
  | @map i j _ _ _ a f hf rank child =>
    exact congrArg₂ (fun u t => FiniteDiagram.row (C := Band.regionWire L j) u t)
      (child node leaf)
      (copZ_eq L _).symm
  | @comap i j _ _ _ a f hf rank child =>
    exact congrArg₂ (fun u t => FiniteDiagram.col (C := Band.regionWire L i) u t)
      (child node leaf)
      (copZ_eq L _).symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
