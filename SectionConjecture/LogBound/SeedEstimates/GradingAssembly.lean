import SectionConjecture.LogBound.SeedEstimates.GradingProduct
import SectionConjecture.LogBound.SeedEstimates.LandingInputs

/-!
# The actual grading in the frame of the reference input

Use one common displaced mark at every entry. The grading at that mark
does not depend on the dyadic return to the reference frame.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox Period

universe z v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

theorem PairRequest.marked_pair (q : PairRequest B E) :
    ∀ᵂ M, ∀ [IndexWorld M] {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {p : ★(EmbeddingReturn E.1)} {G : GL I (★ℂ)},
      GradingAt (m := q.n) (fun p => q.Y.shot (q.mark p)) p G →
      GradingAt q.input.shot p (glTens (G, glDual G)) := by
  let f := fun p => q.Y.shot (q.mark p)
  eventually M =>
  intro _ I _ _ _ p G g
  rw [q.input_eq]
  exact ‡(GradingAt.tensor (m := q.n) (n := q.n) f (fun p => (f p).dual)) g
    (‡(GradingAt.dual (n := q.n) f) g)

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission}

theorem Assembly.marked (f : Assembly q a) :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (b : ∀ i, (q.ask i).Data u measured pk L)
      {π : S.Pick} {A : Type w} (t : ∀ i, WindowChart (b i).lift π A)
      (p : ★(EmbeddingReturn E.1)),
      (∀ i, GradingAt (q.ask i).input.shot p (t i).grading) →
      GradingAt s.shot p (f.centreGrading b t) := by
  induction f with
  | pair r =>
    eventually M =>
    intro _ _ _ S u measured Ctr pk L b π A t p h
    exact h ()
  | unit =>
    eventually M =>
    intro _ _ _ S u measured Ctr pk L b π A t p _
    exact ‡(GradingAt.unit (P := EmbeddingReturn E.1)) p
  | @dual s _ _ x ih =>
    eventually M =>
    intro _ _ _ S u measured Ctr pk L b π A t p h
    exact ‡(GradingAt.dual s.shot) (‡ih b t p h)
  | @tensor s r _ _ _ _ x y ih jh =>
    eventually M =>
    intro _ _ _ S u measured Ctr pk L b π A t p h
    exact ‡(GradingAt.tensor s.shot r.shot)
      (‡ih (fun i => b (.inl i)) (fun i => t (.inl i)) p (fun i => h (.inl i)))
      (‡jh (fun i => b (.inr i)) (fun i => t (.inr i)) p (fun i => h (.inr i)))

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
