import SectionConjecture.LogBound.SeedEstimates.PlanSumReading

/-!
# Measurement of the prescribed subquotients

Trmark 298–318 and 372–378. The Betti matrix is that of the last
evaluated arrow. Its numerator and its two integral turns are read
at the same return, before testing the phases on the displaced disk.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows OrdinaryTree LeafSeat
open scoped LaurentSeries Alphabet Grid

universe v w

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m n : FI} {B : P → PointComparison m} {C : P → PointComparison n}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}
variable {f : Arrow R m n} {ag : f.agrees φ B C}

/-- The turn for the reading is fixed by the initial marked comparison. -/
theorem Plan.shows_zero (h : Plan φ m B F) :
    ∀ᵂ M, ∀ (l q : ★P) (u : ★(ℤ → GL m.α ℤ_[2])),
      ☆(h.IntegralTurns (fun _ => 1) l q u) →
      ☆(Motion.liftTurn ⬡(☆(u 0)) = Motion.read (Motion.frame (h.basis (fun _ => 1))) ((B q).move 0)) := by
  eventually M =>
  intro l q u turns
  transfer +merge [turns]
  exact (turns.shows (fun _ => 1) 0).1

set_option maxHeartbeats 400000 in
/-- Use the specified basis and integral action at the image. This
also allows the final displayed basis, which need not be the basis
obtained by the recursive quotient construction. -/
theorem Plan.reading_image {h : Plan φ m B F} {epi : Function.Surjective f.betti.mulVec}
    (child : h.hasReading.{v,w}) (basis : GL n.α ℚ)
    (test : P → P → (ℤ → GL n.α ℤ_[2]) → Prop)
    (projects : ∀ l q u, test l q u →
      Motion.liftTurn (u 0) = Motion.read (Motion.frame basis) ((C q).move 0) ∧
      ∃ v, h.IntegralTurns (fun _ => 1) l q v) :
    (h.map f ag epi).readsIn.{v,w} basis
      (fun K {_} data node leaf =>
        (h.integralGraph K data node leaf).row (C := Band.regionWire K n)
          (copZ K (f.framed (h.basis (fun _ => 1)) basis).cleared.val)) test := by
  unfold Plan.hasReading at child
  unfold Plan.readsIn at *
  intro Param _ band Λ node data act leaf
  eventually M =>
  intro _ _ _ S _ s I _ _ _ X A D ev arrows l q u turns sector Ctr pk Φ laws r cost Z edges
    bounds a t β depth N b d π wide c w L ph lw x leaves
  obtain ⟨v, hv⟩ : ∃ v : ★(ℤ → GL m.α ℤ_[2]), ☆(h.IntegralTurns (fun _ => 1) l q v) := by
    transfer +merge [turns]
    exact (projects _ _ _ turns).2
  have up : ☆(Motion.liftTurn ⬡(☆(u 0)) = Motion.read (Motion.frame basis)
      ((C q).move 0)) := by
    transfer +merge [turns]
    exact (projects _ _ _ turns).1
  have down := ‡h.shows_zero l q v hv
  cases ev with
  | @map _ _ i _ _ _ _ _ _ _ Y _ z H E _ g index hf hs dg =>
    let edge : StageArrow S := { I := i, J := I, dr := z, betti := Y.rat X z }
    have ord := last_order (r := s.sameArrow) (a := h.arrows) (c := evaluatedArrows g)
      (x := ⟨m, n, f⟩) (y := edge) arrows
    have br : g.CentreBounds (fun t => Z (some t)) r := bounds.2
    obtain ⟨e, he, cy, read⟩ := ‡(child band node data act leaf) g ord.1 l q v hv sector pk (fun t => Φ (some t))
      laws.1 cost.2 _ edges.1 br b d π wide c w ph lw x leaves
    obtain ⟨_, j, _, hj, _⟩ := ord.2
    have cx := centre_cost (Z := Z none) cost.1 bounds.1
    have ny := centre_node (g.betti_node (pk c)) (br.root c)
    have nx := centre_node ((g.map index hf hs dg).betti_node (pk c)) (bounds.1 c)
    have step := centre_edge (bettiEdge_of_goodMap hf (pk c)) (edges.2 c)
    have num := ‡(f.stage_numerator ag (h.basis (fun _ => 1)) basis) edge e j he hj ord.2 (pk c) (cut band π)
    have ans := ‡(PlanStep.row m n (f.framed (h.basis (fun _ => 1))
      basis).cleared.val)
      (h := basis) (q := j) (r := Y.rat X z (pk c))
      (U := fun k => bettiCase (atCentre X (Z none c X))
        (Φ none c X (H.map (castL z)) D (ph k).s) D ⟨pk c, β, w, ph k⟩)
      (H := fun k => X.across (pk c) (ph k).turn (pk c) 0)
      (‡(Coordinates.turn n) j hj ☆(u 0)) wide (fun k => cy c w (ph k))
      (fun k => cx c w (ph k)) (fun _ => ny.across ..) (fun _ => nx.across ..)
      (fun _ => step.across ..)
      (fun k => bettiCase_onto_of_gap (q := ⟨pk c, β, w, ph k⟩) d.gap ny nx step
        ((hf.msurj _).mpr hs) (dg _) (sector _) (laws.2.1 c w (ph k)))
      (fun a b ha hb => num a b ☆(v 0) ☆(u 0) q ha hb down up) read
    refine ⟨j, hj, cx, ?_⟩
    simp only [tree, compile, SourceRecipe.src, SourceRecipe.wire]
    rw [← index]
    refine ‡(PlanStep.compiled n) ans ?_ ?_ ?_
    · unfold cut
      transfer +merge
      rfl
    · unfold SameHom cut
      transfer +merge
      rfl
    · unfold cut
      transfer +merge
      rfl

/-- Use the recursive quotient basis at an interior image. -/
theorem Plan.reading_map {h : Plan φ m B F} {epi : Function.Surjective f.betti.mulVec}
    (child : h.hasReading.{v,w}) : (h.map f ag epi).hasReading.{v,w} := by
  refine reading_image (ag := ag) (epi := epi) child
    ((h.map f ag epi).basis (fun _ => 1)) ((h.map f ag epi).IntegralTurns (fun _ => 1)) ?_
  intro l q u turns
  exact ⟨(turns.shows (fun _ => 1) 0).1, turns.2.choose, turns.2.choose_spec.1⟩

set_option maxHeartbeats 400000 in
/-- The pullback uses the same arrow in the opposite direction with a hot summand. -/
theorem Plan.reading_comap {h : Plan φ n C G} {mono : Function.Injective f.betti.mulVec}
    (child : h.hasReading.{v,w}) : (h.comap f ag mono).hasReading.{v,w} := by
  unfold Plan.hasReading Plan.readsIn at *
  intro Param _ band Λ node data act leaf
  eventually M =>
  intro _ _ _ S _ s I _ _ _ X A D ev arrows l q u turns sector Ctr pk Φ laws r cost Z edges
    bounds a t β depth N b d π wide c w L ph lw x leaves
  obtain ⟨v, hv⟩ : ∃ v : ★(ℤ → GL n.α ℤ_[2]), ☆(h.IntegralTurns (fun _ => 1) l q v) := by
    transfer +merge [turns]
    exact ⟨turns.2.choose, turns.2.choose_spec.1⟩
  have up := ‡(h.comap f ag mono).shows_zero l q u turns
  have down := ‡h.shows_zero l q v hv
  cases ev with
  | @comap _ _ _ _ _ _ i _ _ _ _ Y z H _ E g index hf hi dg =>
    let edge : StageArrow S := { I := I, J := i, dr := z, betti := X.rat Y z }
    have ord := last_order (r := s.sameArrow) (a := h.arrows) (c := evaluatedArrows g)
      (x := ⟨m, n, f⟩) (y := edge) arrows
    have br : g.CentreBounds (fun t => Z (some t)) r := bounds.2
    obtain ⟨e, he, cy, read⟩ := ‡(child band node data act leaf) g ord.1 l q v hv sector pk (fun t => Φ (some t))
      laws.1 cost.2 _ edges.1 br b d π wide c w ph lw x leaves
    obtain ⟨j, _, hj, _⟩ := ord.2
    have cx := centre_cost (Z := Z none) cost.1 bounds.1
    have ny := centre_node (g.betti_node (pk c)) (br.root c)
    have nx := centre_node ((g.comap index hf hi dg).betti_node (pk c)) (bounds.1 c)
    have step := centre_edge (bettiEdge_of_goodMap hf (pk c)) (edges.2 c)
    have num := ‡(f.stage_numerator ag ((h.comap f ag mono).basis (fun _ => 1))
      (h.basis (fun _ => 1))) edge j e hj he ord.2 (pk c) (cut band π)
    have ans := ‡(PlanStep.col m n (f.framed ((h.comap f ag mono).basis (fun _ => 1))
      (h.basis (fun _ => 1))).cleared.val)
      (g := (h.comap f ag mono).basis (fun _ => 1)) (e := j) (r := X.rat Y z (pk c))
      (T := fun k => bettiCase (atCentre X (Z none c X))
        (Φ none c X (H.comap (castL z)) D (ph k).s) D ⟨pk c, β, w, ph k⟩)
      (G := fun k => X.across (pk c) (ph k).turn (pk c) 0)
      (‡(Coordinates.turn m) j hj ☆(u 0)) wide (fun k => cx c w (ph k))
      (fun k => cy c w (ph k)) (fun _ => nx.across ..) (fun _ => ny.across ..)
      (fun _ => step.across ..)
      (fun k => bettiCase_into_of_gap (q := ⟨pk c, β, w, ph k⟩) d.gap nx ny step
        ((hf.minj _).mpr hi) (dg _) (sector _) (laws.2.1 c w (ph k)))
      (fun a b ha hb => num a b ☆(u 0) ☆(v 0) q ha hb up down) read
    refine ⟨j, hj, cx, ?_⟩
    simp only [tree, compile, SourceRecipe.src, SourceRecipe.wire]
    rw [← index]
    refine ‡(PlanStep.compiled m) ans ?_ ?_ ?_
    · unfold cut
      transfer +merge
      rfl
    · unfold SameHom cut
      transfer +merge
      rfl
    · unfold cut
      transfer +merge
      rfl

/-- Every finite ordinary plan with the prescribed evaluations and integral
returns reads its own issued relation in the recursively chosen bases. -/
theorem Plan.reading (p : Plan φ m B F) : p.hasReading.{v,w} := by
  induction p with
  | fuel s => exact reading_fuel s
  | plus _ _ x y => exact reading_plus x y
  | map _ _ _ _ x => exact reading_map x
  | comap _ _ _ _ x => exact reading_comap x

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
