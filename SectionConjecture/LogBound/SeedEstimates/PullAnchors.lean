import SectionConjecture.LogBound.SeedEstimates.WordFrames
import SectionConjecture.LogBound.SeedEstimates.IncidentGraph
import SectionConjecture.LogBound.SeedEstimates.AlongDiagram
import SectionConjecture.LogBound.SeedEstimates.JoinFrames

/-!
# Pull the hot and cold anchors of an issued page back to the measured frames

Trmark 194–211 and 299–318. The source at a new incidence contains a
copy of its new vertex. Its coordinates move with those of the vertex.
The output uses the same change in every incidence in which it occurs.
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

/-- Precompose the measured inputs with the inverse vertex changes. -/
def Plan.pullAnchors (p : Plan φ i X F) (L : Region) {Λ : Type v} (data : Λ → PairedData) :
    p.TicketFrames L → ∀ (node : p.tree.Code → Λ),
      (∀ l, (data (node l)).W →+ (data (node l)).W) →
      ((p.tree.compile node).stdWire L data).W →+ ((p.tree.compile node).stdWire L data).W := by
  induction p with
  | fuel s => exact fun _ _ leaf => leaf ()
  | plus a b left right =>
    intro z node leaf
    exact (left z.1 (node ∘ Sum.inl) (fun l => leaf (.inl l))).prodMap
      (right z.2 (node ∘ Sum.inr) (fun l => leaf (.inr l)))
  | map a f hf rank child =>
    exact fun z node leaf => (child z.1 node leaf).prodMap (cop z.2.1⁻¹.val)
  | comap a f hf rank child =>
    exact fun z node leaf => (cop z.2.1⁻¹.val).prodMap (child z.1 node leaf)

set_option maxHeartbeats 400000 in
/-- The whole page, with its actual domain, after applying the changes
at both ends of every edge. No change to the Betti return is needed. -/
theorem Plan.incident_along (p : Plan φ i X F) (L : Region) {Λ : Type v} (data : Λ → PairedData)
    (z : p.TicketFrames L) (node : p.tree.Code → Λ)
    (leaf raw : ∀ l, FiniteDiagram (data (node l)) (Band.regionWire L (p.tree.input l).1))
    (pull : ∀ l, (data (node l)).W →+ (data (node l)).W)
    (base : ∀ l, (leaf l).Along (raw l) (pull l) (cop (p.openingAt L z l).hot⁻¹.val)) :
    (p.incidentGraph L data (p.readEdges L true z) node leaf).Along
      (p.incidentGraph L data (p.readEdges L false z) node raw)
      (p.pullAnchors L data z node pull) (cop (p.topChange L z)⁻¹.val) := by
  induction p with
  | fuel => exact base ()
  | @plus i j _ _ _ _ a b left right =>
    have e := left z.1 (node ∘ Sum.inl) (fun l => leaf (.inl l)) (fun l => raw (.inl l))
      (fun l => pull (.inl l)) (fun l => base (.inl l))
    have e' := right z.2 (node ∘ Sum.inr) (fun l => leaf (.inr l)) (fun l => raw (.inr l))
      (fun l => pull (.inr l)) (fun l => base (.inr l))
    let g := a.topChange L z.1
    let h := b.topChange L z.2
    have sq := joinBands_frames L i j g⁻¹ h⁻¹
    rw [show glSum (g⁻¹, h⁻¹) = (glSum (g, h))⁻¹ from _root_.map_inv glSum (g, h)] at sq
    exact e.sum (E := Band.regionWire L (FI.of (i.α ⊕ j.α))) e' (word_bijective g⁻¹).2
      (word_bijective h⁻¹).2 (word_bijective (glSum (g, h))⁻¹).1 (joinBands_onto L i j) sq
  | @map i j _ _ _ a f hf rank child =>
    exact (child z.1 node leaf raw pull base).row (C := Band.regionWire L j)
      (word_bijective (a.topChange L z.1)⁻¹).2 (word_bijective z.2.1⁻¹).1
      (word_square z.2.1 z.2.2 (a.topChange L z.1))
  | @comap i j _ _ _ a f hf rank child =>
    exact (child z.1 node leaf raw pull base).col (C := Band.regionWire L i)
      (word_bijective z.2.1⁻¹).1 (word_square (a.topChange L z.1) z.2.2 z.2.1)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
