import SectionConjecture.LogBound.SeedEstimates.ArrowOrder
import SectionConjecture.LogBound.SeedEstimates.CoordinateGoals
import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import SectionConjecture.LogBound.SeedEstimates.OrderedStage
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.RealizationCost

/-!
# The weight gauge of an ordered evaluation

Use the actual Betti arrows at the measured reference pick. Strictness
identifies the ordinary weight of every image and inverse image.
The comparison at a leaf concerns only its own reference gauge.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Nonstandard Grid Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open OrdinaryTree MatrixApprox
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}

set_option maxHeartbeats 400000 in
theorem Plan.strict_gauge (d : Plan φ m B F) (W : ModuleFlag ℚ m) (strict : d.Strict W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} [Giant S.k] {s : Stage R P S}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    (ev : Evaluation s.realizes d.tree X A D) (t : S.Pick),
    List.Forall₂ s.sameArrow d.arrows (evaluatedArrows ev) →
    (∀ c (U : ModuleFlag ℚ (d.tree.input c).2.n), WeightAt (d.tree.input c).2.shot U →
      ∀ e : (d.tree.input c).2.n.α ≃ (ev.node c).J, Coordinates (d.tree.input c).2.n e →
      Matches S.dust (rootK S.k) (U.map (basisMap ℚ e)) ((ev.node c).E t)) →
    ∃ e : m.α ≃ I, Coordinates m e ∧
      Matches S.dust (rootK S.k) (W.map (basisMap ℚ e)) (D t) := by
  induction d with
  | fuel r =>
    eventually M =>
    intro _ _ _ S _ s I _ _ _ X A D ev t arrows leaves
    cases ev with
    | fuel ν valid system index =>
      obtain ⟨e, _, he, _⟩ := system.1
      exact ⟨e, he, leaves () W strict e he⟩
  | @plus m n B C F G a b ha hb =>
    obtain ⟨_, U, V, hu, hv, rfl⟩ := strict
    have left := ha U hu
    have right := hb V hv
    eventually M =>
    intro _ _ _ S _ s I _ _ _ X A D ev t arrows leaves
    cases ev with
    | @plus _ _ i _ _ _ j _ _ _ X Y F G D E v₀ v₁ =>
      change List.Forall₂ s.sameArrow (a.arrows ++ b.arrows)
        (evaluatedArrows v₀ ++ evaluatedArrows v₁) at arrows
      have len : a.arrows.length = (evaluatedArrows v₀).length := a.arrow_count v₀
      have first : List.Forall₂ s.sameArrow a.arrows (evaluatedArrows v₀) := by
        have step := List.forall₂_take_append _ _ _ arrows
        rw [← len, List.take_left] at step
        exact step
      have second : List.Forall₂ s.sameArrow b.arrows (evaluatedArrows v₁) := by
        have step := List.forall₂_drop_append _ _ _ arrows
        rw [← len, List.drop_left] at step
        exact step
      obtain ⟨e, he, h⟩ := ‡left v₀ t first (fun c => leaves (.inl c))
      obtain ⟨q, hq, k⟩ := ‡right v₁ t second (fun c => leaves (.inr c))
      refine ⟨e.sumCongr q, ‡(Coordinates.sum m n) e q he hq, ?_⟩
      rw [← coordinates_plus]
      exact h.sum k
  | @map m n B C F a f ag epi ha =>
    obtain ⟨_, U, hu, rfl⟩ := strict
    have child := ha U hu
    eventually M =>
    intro _ _ _ S _ s I _ _ _ X A D ev t arrows leaves
    cases ev with
    | @map _ _ i _ _ _ _ _ _ _ Y _ v H E _ r _ _ _ dg =>
      let edge : StageArrow S := { I := i, J := I, dr := v, betti := Y.rat X v }
      have ord := last_order (r := s.sameArrow) (a := a.arrows) (c := evaluatedArrows r)
        (x := ⟨m, n, f⟩) (y := edge) arrows
      obtain ⟨e, he, h⟩ := ‡child r t ord.1 leaves
      obtain ⟨e', q, he', hq, _, betti⟩ := ord.2
      have ee : e = e' := ‡(Coordinates.unique m) he he'
      subst e'
      have mat : (Y.rat X v t).submatrix q e = f.betti := betti t
      refine ⟨q, hq, ?_⟩
      rw [← mat, ← coordinates_map]
      exact h.map (rootK_ge_one S.k) (dg t)
  | @comap m n B C G a f ag mono ha =>
    obtain ⟨_, U, hu, rfl⟩ := strict
    have child := ha U hu
    eventually M =>
    intro _ _ _ S _ s I _ _ _ X A D ev t arrows leaves
    cases ev with
    | @comap _ _ _ _ _ _ j _ _ _ _ Y v H _ E r _ _ _ dg =>
      let edge : StageArrow S := { I := I, J := j, dr := v, betti := X.rat Y v }
      have ord := last_order (r := s.sameArrow) (a := a.arrows) (c := evaluatedArrows r)
        (x := ⟨m, n, f⟩) (y := edge) arrows
      obtain ⟨q, hq, h⟩ := ‡child r t ord.1 leaves
      obtain ⟨e, q', he, hq', _, betti⟩ := ord.2
      have eq : q = q' := ‡(Coordinates.unique n) hq hq'
      subst q'
      have mat : (X.rat Y v t).submatrix q e = f.betti := betti t
      refine ⟨e, he, ?_⟩
      rw [← mat, ← coordinates_comap]
      exact h.comap (rootK_ge_one S.k) (dg t)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
