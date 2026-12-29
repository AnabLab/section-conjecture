import SectionConjecture.LogBound.SeedEstimates.FrameIncidence

/-!
# Coherence of the changes at the vertices

Trmark 194–211. The unchanged ticket witnesses the identity. Two
changes compose in the same order on the full tree and its openings.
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

/-- Keep the actual matrices, and use the identity at every vertex. -/
def Plan.trivialChanges (p : Plan φ i X F) (L : Region) :
    p.TicketFrames L → p.TicketFrames L := by
  induction p with
  | fuel _ => exact fun u => ⟨1, 1, u.arrow⟩
  | plus _ _ left right => exact fun u => (left u.1, right u.2)
  | map _ _ _ _ child | comap _ _ _ _ child => exact fun u => (child u.1, 1, u.2.2)

/-- Simultaneous identity witnesses for all intermediate incidences
and the two ends of the actual leaf openings. -/
theorem Plan.trivialChanges_spec (p : Plan φ i X F) (L : Region) (u : p.TicketFrames L) :
    p.topChange L (p.trivialChanges L u) = 1 ∧
    p.readEdges L true (p.trivialChanges L u) = p.readEdges L false u ∧
    ∀ c, p.openingAt L (p.trivialChanges L u) c =
      ⟨1, 1, (p.openingAt L u c).arrow⟩ := by
  induction p with
  | fuel _ => exact ⟨rfl, rfl, fun _ => rfl⟩
  | plus a b left right =>
    obtain ⟨l, el, ol⟩ := left u.1
    obtain ⟨r, er, orr⟩ := right u.2
    refine ⟨(congrArg glSum (congrArg₂ Prod.mk l r)).trans (map_one glSum),
      congrArg₂ Prod.mk el er, ?_⟩
    intro c
    cases c with
    | inl x => exact ol x
    | inr y => exact orr y
  | map a f hf rank child =>
    obtain ⟨e, he, o⟩ := child u.1
    refine ⟨rfl, congrArg₂ Prod.mk he ?_, o⟩
    change inFrames 1 u.2.2 (a.topChange L (a.trivialChanges L u.1)) = u.2.2
    rw [e]
    simp [inFrames]
  | comap a f hf rank child =>
    obtain ⟨e, he, o⟩ := child u.1
    refine ⟨rfl, congrArg₂ Prod.mk he ?_, o⟩
    change inFrames (a.topChange L (a.trivialChanges L u.1)) u.2.2 1 = u.2.2
    rw [e]
    simp [inFrames]

/-- Apply a second frame change. In one step, compose the changes.
In two steps, apply the first change to the arrows before the second. -/
def Plan.twice (p : Plan φ i X F) (L : Region) (oneStep : Bool) :
    p.TicketFrames L → p.TicketFrames L → p.TicketFrames L := by
  induction p with
  | fuel _ =>
    exact fun u v =>
      if oneStep then ⟨v.hot * u.hot, v.seed * u.seed, u.arrow⟩
      else ⟨v.hot, v.seed, u.seed * u.arrow * u.hot⁻¹⟩
  | plus _ _ left right =>
    exact fun u v => (left u.1 v.1, right u.2 v.2)
  | map a _ _ _ child =>
    exact fun u v => (child u.1 v.1,
      if oneStep then (v.2.1 * u.2.1, u.2.2)
      else (v.2.1, inFrames u.2.1 u.2.2 (a.topChange L u.1)))
  | comap a _ _ _ child =>
    exact fun u v => (child u.1 v.1,
      if oneStep then (v.2.1 * u.2.1, u.2.2)
      else (v.2.1, inFrames (a.topChange L u.1) u.2.2 u.2.1))

/-- The same order works simultaneously at every occurrence, including
both ends of comaps and the inherited block action at a sum. -/
theorem Plan.twice_spec (p : Plan φ i X F) (L : Region) (u v : p.TicketFrames L) :
    p.topChange L (p.twice L true u v) = p.topChange L v * p.topChange L u ∧
    p.topChange L (p.twice L false u v) = p.topChange L v ∧
    p.readEdges L true (p.twice L true u v) = p.readEdges L true (p.twice L false u v) ∧
    ∀ c, let g := p.openingAt L (p.twice L true u v) c
         let h := p.openingAt L (p.twice L false u v) c
         g.seed * g.arrow * g.hot⁻¹ = h.seed * h.arrow * h.hot⁻¹ := by
  induction p with
  | fuel s =>
    refine ⟨rfl, rfl, rfl, fun _ => ?_⟩
    change v.seed * u.seed * u.arrow * (v.hot * u.hot)⁻¹ =
      v.seed * (u.seed * u.arrow * u.hot⁻¹) * v.hot⁻¹
    rw [_root_.mul_inv_rev]
    group
  | plus a b left right =>
    obtain ⟨l, l', le, lo⟩ := left u.1 v.1
    obtain ⟨r, r', re, ro⟩ := right u.2 v.2
    refine ⟨(congrArg glSum (congrArg₂ Prod.mk l r)).trans
        (_root_.map_mul glSum (a.topChange L v.1, b.topChange L v.2)
          (a.topChange L u.1, b.topChange L u.2)),
      congrArg glSum (congrArg₂ Prod.mk l' r'), congrArg₂ Prod.mk le re, ?_⟩
    intro c
    cases c with
    | inl x => exact lo x
    | inr y => exact ro y
  | map a f hf rank child =>
    obtain ⟨e, e', he, o⟩ := child u.1 v.1
    refine ⟨rfl, rfl, congrArg₂ Prod.mk he ?_, o⟩
    change inFrames (v.2.1 * u.2.1) u.2.2 (a.topChange L (a.twice L true u.1 v.1)) =
      inFrames v.2.1 (inFrames u.2.1 u.2.2 (a.topChange L u.1))
        (a.topChange L (a.twice L false u.1 v.1))
    rw [e, e', inFrames_mul]
  | comap a f hf rank child =>
    obtain ⟨e, e', he, o⟩ := child u.1 v.1
    refine ⟨rfl, rfl, congrArg₂ Prod.mk he ?_, o⟩
    change inFrames (a.topChange L (a.twice L true u.1 v.1)) u.2.2 (v.2.1 * u.2.1) =
      inFrames (a.topChange L (a.twice L false u.1 v.1))
        (inFrames (a.topChange L u.1) u.2.2 u.2.1) v.2.1
    rw [e, e', inFrames_mul]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
