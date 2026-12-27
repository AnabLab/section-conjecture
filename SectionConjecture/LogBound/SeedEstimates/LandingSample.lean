import SectionConjecture.LogBound.SeedEstimates.PrimitiveBridge
import SectionConjecture.LogBound.SeedEstimates.LandingChart
import SectionConjecture.LogBound.SeedEstimates.RequestTarget

/-!
# Reading a returned slot in the displaced chart

The comparison is taken before the choice of either sampling angle.
The chart is independent of the reference lifts used by the evaluation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid
open scoped Classical

universe z v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace PairRequest

variable (q : PairRequest B E)

/-- Read the actual mark on the diagonal return. -/
theorem Data.landing_sample (ℓ : ℕ → PrescribedBranch ℂ) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : q.Data u measured pk L) {π : S.Pick} {A : Type w}
      (t : LandingChart a.lift π A) (l : A) (p : ★(EmbeddingReturn E.1)),
      ☆((M5.ReturnSlot.mk ⬡(a.i) ⬡(a.family) ⬡(t.step l)
        ⬡(t.a l) ⬡(t.b l)).read = (q.slotAt (atLanding p)).read) →
      ∀ (i : ★ℕ) (θ : ★Spin) {β : ★ℝ} (h : S.Phase β),
      h.s = ☆(swirl ((ℓ i).S true) θ) →
      h.sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      h.turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      t.data.RealizesAt () l h (n := q.frame)
        ☆(q.sampleAt (ℓ i) (atLanding p) (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)) := by
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a π A t l p same i θ β h hs sector turn
  let m := ixOf t.data.ν.J
  let y : Scale.Sm m := t.data.note () l h
  have read : ☆((⟨m, y⟩ : Σ k : FI, Smooth k.α) =
      M5.ReturnSlot.read ⟨⬡(a.i), ⬡(a.family), ⬡(t.step l),
        ⬡(t.a l), ⬡(t.b l)⟩ ⬡(h.s) ⬡(h.sector) ⬡(h.turn)) :=
    ‡M5.read_on_return (i := a.i) (X := a.family) (t.step l)
      (t.a l) (t.b l) h.s h.sector h.turn
  change ☆((⟨m, y⟩ : Σ k : FI, Smooth k.α) =
    ⟨q.frame, ⬡(☆(q.sampleAt (ℓ i) (atLanding p) (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)))⟩)
  transfer +merge [read, same, hs, sector, turn]
  rw [read, same, hs, sector, turn]
  exact q.slotAt_read _ _ _ _

end PairRequest
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
