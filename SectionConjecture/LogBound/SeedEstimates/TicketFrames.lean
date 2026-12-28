import SectionConjecture.LogBound.SeedEstimates.WordInstruction

/-!
# The incident frames of a finite ordinary diagram

Trmark 194–211 and 299–318. A hot tensor frame and a closed seed
frame are the two ends of a leaf column. Each unary operation retains
the actual cleared arrow and the change of the other frame. A sum has
the ordered sum frame. No lattice is recovered by taking a kernel over
the finite coefficient ring.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5 OrdinaryTree LeafSeat Transport
open scoped LaurentSeries Grid Alphabet

/-- The finite opening from the hot tensor to the seed and its two
coordinate changes. A change of coordinates is inverse to the frame action. -/
structure OpeningFrames (L : Region) (i : FI) where
  hot : GL i.α (Word L)
  seed : GL i.α (Word L)
  arrow : GL i.α (Word L)

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ} {i : FI}
    {X : P → PointComparison i}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ i}

/-- One change for each new vertex. The incidence of a map goes towards
the new vertex, that of a comap goes back into the child. -/
def Plan.TicketFrames (p : Plan φ i X F) (L : Region) : Type := by
  induction p with
  | fuel s => exact OpeningFrames L s.n
  | plus _ _ left right => exact left × right
  | @map i j _ _ _ _ _ _ _ child => exact child × GL j.α (Word L) × Matrix j i (Word L)
  | @comap i j _ _ _ _ _ _ _ child => exact child × GL i.α (Word L) × Matrix j i (Word L)

/-- Read the frame at the output, respecting the order at sums. -/
def Plan.topChange (p : Plan φ i X F) (L : Region) : p.TicketFrames L → GL i.α (Word L) := by
  induction p with
  | fuel s => exact fun x => x.hot
  | plus _ _ left right => exact fun x => glSum (left x.1, right x.2)
  | map | comap => exact fun x => x.2.1

/-- Both changes and the incident arrow of the requested occurrence. -/
def Plan.openingAt (p : Plan φ i X F) (L : Region) :
    p.TicketFrames L → ∀ c : p.tree.Code, OpeningFrames L (p.tree.input c).1 := by
  induction p with
  | fuel s => exact fun x _ => x
  | plus _ _ left right =>
    intro x c
    cases c with
    | inl l => exact left x.1 l
    | inr r => exact right x.2 r
  | map _ _ _ _ child | comap _ _ _ _ child => exact fun x => child x.1

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
