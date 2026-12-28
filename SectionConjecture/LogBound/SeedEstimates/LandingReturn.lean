import SectionConjecture.LogBound.SeedEstimates.RequestedPairs

/-!
# The diagonal return on the final desk

Keep the actual displaced point on both sides of the return.
This commutes with every original pass, preserves the Betti matrix
and all spins, and has identity arithmetic transport.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix HodgeBounds.FourierGates

variable [Tangent.Current] {H J : Hall}

def atLanding (p : EmbeddingReturn H) : EmbeddingReturn H :=
  ⟨p.y, p.y, RingHom.id ℂ, rfl⟩

omit [Tangent.Current] in
theorem atLanding_pass (p : EmbeddingReturn H) (f : Pass H J) :
    (atLanding p).pass f = atLanding (p.pass f) := rfl

theorem atLanding_tr {I : Type} [Fintype I] [DecidableEq I] (X : HodgeEstimate I)
    (p : EmbeddingReturn X.B.D) :
    (X.shot (atLanding p)).tr = 1 := by
  change X.c.panel.tr p.y p.y (X.B.D.via (RingHom.id ℂ) (x := X.B.D.loc p.y)
    (y := X.B.D.loc p.y) (fun _ => rfl)) = 1
  rw [Hall.via_id, ArithmeticSystem.tr_refl]

theorem atLanding_shot {I : Type} [Fintype I] [DecidableEq I] (X : HodgeEstimate I)
    (p : EmbeddingReturn X.B.D) :
    (X.shot (atLanding p)).H = (X.shot p).H ∧
      (X.shot (atLanding p)).spin = (X.shot p).spin ∧
      (X.shot (atLanding p)).tr = 1 :=
  ⟨rfl, rfl, atLanding_tr X p⟩

/-- At the displaced landing the move is the pure flow, hence the
same as the original move normalized by its turn-zero transport.
The packet return need not have the same landing. -/
theorem atLanding_move {I : Type} [Fintype I] [DecidableEq I] (X : HodgeEstimate I)
    (p q : EmbeddingReturn X.B.D) (n : ℤ) :
    (X.shot (atLanding p)).spin = (X.shot q).spin ∧
    (X.shot (atLanding p)).move n = (X.shot q).move n * ((X.shot q).move 0)⁻¹ := by
  refine ⟨rfl, ?_⟩
  have z : (X.shot q).move 0 = (X.shot q).tr := by
    simp [PointComparison.move, PointComparison.flow]
  rw [z, PointComparison.move, PointComparison.move, atLanding_tr, mul_one, mul_inv_cancel_right]
  rfl

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    {N : Generators d} {B : Tests N}

omit [Tangent.Current] in
theorem RefinementChain.back_landing (l : RefinementChain D E) (p : EmbeddingReturn E.1) :
    l.back (atLanding p) = atLanding (l.back p) := by
  induction l with
  | nil => rfl
  | step i l ih =>
    simp only [back] at ih ⊢
    rw [ih]
    rfl

theorem PairRequest.mark_landing (q : PairRequest B E) (p : EmbeddingReturn E.1) :
    q.mark (atLanding p) = atLanding (q.mark p) := by
  unfold mark
  rw [RefinementChain.back_landing]
  rfl

theorem PairRequest.landing_tr (q : PairRequest B E) (p : EmbeddingReturn E.1) :
    (q.Y.shot (q.mark (atLanding p))).tr = 1 := by
  rw [q.mark_landing]
  exact atLanding_tr _ _

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
