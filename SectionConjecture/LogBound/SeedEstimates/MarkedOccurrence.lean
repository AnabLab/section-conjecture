import SectionConjecture.LogBound.SeedEstimates.WindowOccurrence
import SectionConjecture.LogBound.SeedEstimates.GradingAssembly
import SectionConjecture.LogBound.SeedEstimates.PacketEvaluation

/-!
# One actual mark throughout the finite request list

The same chart applies at every lift with the prescribed landing. The
witness for the grading retains the original return, even when its
turn at zero differs from that of the sample.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period HodgeMetric Nonstandard Grid SeedCategory FlagRealization

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

theorem PairRequest.with_mark (q : PairRequest B E) (W : Set E.1.Mark) (hW : IsCompact W) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} [Giant S.k] {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {w : S.Pick → Jump ☆q.X}
      (a : q.Reference u measured w) (π : S.Pick), π ∈ measured →
      ∀ p : ★(EmbeddingReturn E.1), ☆(p.y ∈ W) →
        ∃ t : WindowChart (PairRequest.Reference.atReference.{z,v} a).lift π Unit,
          GradingAt q.input.shot p t.grading ∧
          (∀ z, InSmallDisc (Poly S.k) z →
            WalkAt (n := q.frame) q.walkFlag p z (t.data.flag () z)) ∧
          ∀ y : ★(EmbeddingReturn E.1), ☆(y.y = p.y) →
            ☆((M5.ReturnSlot.mk ⬡((PairRequest.Reference.atReference.{z,v} a).i) ⬡(t.family) ⬡(t.step ()) ⬡(t.a ()) ⬡(t.b ())).read =
              (q.slotAt (atLanding y)).read) := by
  eventually M =>
  intro _ _ _ S _ u measured w a π pay p hp
  let : Finite (Ix.E ☆q.n) := a.finite
  obtain ⟨t, read, here, walk⟩ := ‡(q.on_compact W hW) a.lift π pay a.fixed p hp
  refine ⟨t, ‡q.marked_pair here, walk, ?_⟩
  intro y eq
  dsimp only [PairRequest.Reference.atReference, PairRequest.Reference.data]
  transfer +merge [eq, read]
  have same : atLanding y = atLanding p := by
    simp only [atLanding, eq]
  rw [same]
  exact read

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
