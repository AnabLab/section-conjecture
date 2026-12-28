import SectionConjecture.LogBound.SeedEstimates.EnlargedRegion
import SectionConjecture.LogBound.SeedEstimates.LandingChart
import SectionConjecture.LogBound.SeedEstimates.LandingReturn
import SectionConjecture.LogBound.SeedEstimates.LandingWindow

/-!
# Both analytic arms at the landing of an original detector request

Use the detector's original frame and a fixed compact window on the
final desk. The same depth works at every lift in that window.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open HodgeBounds HodgeBounds.FourierGates
open scoped Classical

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace PairRequest

variable (q : PairRequest B E)

/-- The two arms use the same diagonal step. Enlarging the domain of
the estimate leaves the detector's original slot reading unchanged. -/
theorem chart_at (W : Set E.1.Mark) {V : Set q.Y.B.D.Mark} {k m : ℕ} {v : ℝ}
    (good : (q.onWindow V k).Good m)
    (bounds : ∀ p : EmbeddingReturn E.1, p.y ∈ W →
      (q.onWindow V k).Ready (q.mark p).y v ∧ ‖(q.slotAt p).a‖ ≤ Real.exp v ∧
        ‖(q.slotAt p).b‖ ≤ Real.exp v) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} [Giant S.k] {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} [Finite (Ix.E ☆q.n)] {X : EstimateFamily ☆q.n}
      (r : PairLift u measured X q.Y q.mark q.active q.idle) (π : S.Pick), π ∈ measured →
      ☆(X = q.onWindow V k) → ∀ p : ★(EmbeddingReturn E.1), ☆(p.y ∈ W) →
        ∃ t : LandingChart r π Unit,
          ☆((M5.ReturnSlot.mk q.n X ⬡(t.step ()) ⬡(t.a ()) ⬡(t.b ())).read = (q.slotAt (atLanding p)).read) ∧
          ☆(HEq ⬡(t.y) (q.mark p).y) ∧
          ☆(HEq ⬡(t.a ()) (q.slotAt p).a) ∧ ☆(HEq ⬡(t.b ()) (q.slotAt p).b) := by
  let U := {p : EmbeddingReturn E.1 | p.y ∈ W}
  let c := fun p : EmbeddingReturn E.1 => (q.mark (atLanding p)).y
  let a := fun p : EmbeddingReturn E.1 => (q.slotAt (atLanding p)).a
  let b := fun p : EmbeddingReturn E.1 => (q.slotAt (atLanding p)).b
  have hr : ∀ p ∈ U, (q.onWindow V k).Ready (c p) v := fun p hp => (bounds (atLanding p) hp).1
  have ha : ∀ p ∈ U, ‖a p‖ ≤ Real.exp v := fun p hp => (bounds (atLanding p) hp).2.1
  have hb : ∀ p ∈ U, ‖b p‖ ≤ Real.exp v := fun p hp => (bounds (atLanding p) hp).2.2
  eventually M =>
  intro _ _ _ S _ u measured _ X r π paid same p hp
  have step : ∃ (w : X.Step) (x y : X.Slope),
      ☆(HEq w (q.mark (atLanding p)) ∧ HEq x (a p) ∧ HEq y (b p)) := by
    transfer [same]
    subst X
    exact ⟨_, _, _, HEq.rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨w, x, y, hw⟩ := step
  have low : BoundLE Limited (Poly S.k) := BoundLE.subpower.trans BoundLE.poly
  let : Finite (ScalarCopy.Labels.columns q.n).E := (inferInstance : Finite (Ix.E ☆q.n))
  have hin : ☆(p ∈ U) := hp
  obtain ⟨A, eA⟩ := ‡(AnalyticFrame.walk_window good c a hr ha) low p hin
  obtain ⟨B, eB⟩ := ‡(AnalyticFrame.walk_window good c b hr hb) low p hin
  refine ⟨{
    y := X.landing w
    step := fun _ => w
    landing := ?_
    diagonal := ?_
    depth := ☆v
    limited := ‡(limited_fixed v)
    a := fun _ => x
    b := fun _ => y
    ready := ?_
    first_size := ?_
    second_size := ?_
    first_hit := ?_
    second_hit := ?_
    first := A
    second := B
    first_pin := ?_
    second_pin := ?_
    paid := paid
  }, ?_, ?_, ?_, ?_⟩
  · exact fun _ => rfl
  · intro _
    transfer +merge [same, hw]
    subst X
    rw [eq_of_heq hw.1]
    exact q.landing_tr _
  · intro _
    transfer +merge [same, hw, hin]
    subst X
    rw [eq_of_heq hw.1]
    exact hr _ hin
  · intro _
    transfer +merge [same, hw, hin]
    subst X
    rw [eq_of_heq hw.2.1]
    exact ha _ hin
  · intro _
    transfer +merge [same, hw, hin]
    subst X
    rw [eq_of_heq hw.2.2]
    exact hb _ hin
  · intro _
    transfer +merge [same, hw]
    subst X
    rw [eq_of_heq hw.1, q.mark_landing]
    exact ⟨_, rfl⟩
  · intro _
    transfer +merge [same, hw]
    subst X
    rw [eq_of_heq hw.1, q.mark_landing]
    exact ⟨_, rfl⟩
  · intro _ z hz
    rw [eA z hz]
    unfold EstimateFamily.flag EstimateFamily.visit EstimateFamily.landing
    congr 1
    transfer +merge [same, hw]
    subst X
    rw [eq_of_heq hw.1, eq_of_heq hw.2.1]
  · intro _ z hz
    rw [eB z hz]
    unfold EstimateFamily.flag EstimateFamily.visit EstimateFamily.landing
    congr 1
    transfer +merge [same, hw]
    subst X
    rw [eq_of_heq hw.1, eq_of_heq hw.2.2]
  · transfer +merge [same, hw]
    subst X
    rw [eq_of_heq hw.1, eq_of_heq hw.2.1, eq_of_heq hw.2.2]
    rfl
  · transfer +merge [same, hw]
    subst X
    rw [eq_of_heq hw.1, q.mark_landing]
    exact HEq.rfl
  · transfer +merge [hw]
    have h := hw.2.1
    unfold a slotAt at h
    rw [RefinementChain.back_landing] at h
    exact h
  · transfer +merge [hw]
    exact hw.2.2

end PairRequest
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
