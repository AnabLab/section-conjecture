import SectionConjecture.LogBound.SeedEstimates.PlanReading

/-!
# Read the two children of a sum in the original order

Trmark 298–318. Each side has its own positions in the source and
its own zero turn in the nominated frame. The direct sum in the
instruction preserves both orders.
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

set_option maxHeartbeats 400000 in
/-- The sum of the issued readings uses the common family of phases. -/
theorem Plan.reading_plus {h : Plan φ m B F} {j : Plan φ n C G}
    (left : h.hasReading.{v,w}) (right : j.hasReading.{v,w}) :
    (h.plus j).hasReading.{v,w} := by
  unfold Plan.hasReading Plan.readsIn at *
  intro Param _ band Λ node data act leaf
  eventually M =>
  intro _ _ _ S _ s I _ _ _ X A D ev arrows l q u turns sector Ctr pk Φ laws r cost Z edges
    bounds a t β depth N b d π wide c w L ph lw x leaves
  obtain ⟨u₀, u₁, hl, hr, hu⟩ :
      ∃ (u₀ : ★(ℤ → GL m.α ℤ_[2])) (u₁ : ★(ℤ → GL n.α ℤ_[2])),
        ☆(h.IntegralTurns (fun _ => 1) l q u₀) ∧ ☆(j.IntegralTurns (fun _ => 1) l q u₁) ∧
          ☆(u 0) = ☆(glSum (⬡(☆(u₀ 0)), ⬡(☆(u₁ 0)))) := by
    transfer +merge [turns]
    obtain ⟨u₀, u₁, hl, hr, eq⟩ := turns.2
    exact ⟨u₀, u₁, hl, hr, eq 0⟩
  cases ev with
  | @plus _ _ i _ _ _ k _ _ _ X Y A H D E g g' =>
    change List.Forall₂ s.sameArrow (h.arrows ++ j.arrows)
      (evaluatedArrows g ++ evaluatedArrows g') at arrows
    have len : h.arrows.length = (evaluatedArrows g).length := h.arrow_count g
    have first := List.forall₂_take_append _ _ _ arrows
    have second := List.forall₂_drop_append _ _ _ arrows
    rw [← len, List.take_left] at first
    rw [← len, List.drop_left] at second
    have bl : g.CentreBounds (fun v => Z (some (.inl v))) r := bounds.2.1
    have br : g'.CentreBounds (fun v => Z (some (.inr v))) r := bounds.2.2
    obtain ⟨e, he, cx, rx⟩ := ‡(left band (node ∘ Sum.inl) data act
      (fun t i => leaf t (.inl i))) g first l q u₀ hl sector pk
      (fun v => Φ (some (.inl v))) laws.1 cost.2.1 _ edges.1 bl b d π wide c w ph lw x
      (fun i => leaves (.inl i))
    obtain ⟨f, hf, cy, ry⟩ := ‡(right band (node ∘ Sum.inr) data act
      (fun t i => leaf t (.inr i))) g' second l q u₁ hr sector pk
      (fun v => Φ (some (.inr v))) laws.2.1 cost.2.2 _ edges.2.1 br b d π wide c w ph lw x
      (fun i => leaves (.inr i))
    refine ⟨e.sumCongr f, ‡(Coordinates.sum m n) e f he hf,
      centre_cost (Z := Z none) cost.1 bounds.1, ?_⟩
    have all := ‡(PlanStep.sum m n) he hf wide.1
      (fun z => (cx c w (ph z)).good) (fun z => (cy c w (ph z)).good)
      (fun z => g.betti_sound.across ..) (fun z => g'.betti_sound.across ..) rx ry
    rw [hu]
    simp only [show (h.plus j).tree.top = none from rfl, laws.2.2 c w, edges.2.2 c,
      centre_sum (bl.root c).1 (br.root c).1,
      ComparisonFamily.across_sum]
    refine ‡(PlanStep.compiled (FI.of (m.α ⊕ n.α))) all ?_ ?_ ?_
    · transfer +merge
      rfl
    · unfold SameHom
      transfer +merge
      rfl
    · unfold cut
      transfer +merge
      rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
