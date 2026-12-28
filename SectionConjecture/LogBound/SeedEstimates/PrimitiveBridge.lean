import SectionConjecture.LogBound.SeedEstimates.RequestSamples
import SectionConjecture.LogBound.SeedEstimates.GradeSlot

/-!
# A primitive request at the assigned return

Restrict the return on the final desk along the request's own chain.
The selected slope belongs to the original desk. Its value in the
ordered chart is obtained at the landing of the restricted return.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Transport

/-- Changing the reference gauge preserves both marked notes at the
displaced point for every argument, sector and turn. -/
theorem M5.ReturnSlot.read_regauge [Tangent.Current] {n : FI} (X : HodgeEstimate n)
    (g : Matrix n.α n.α X.B.A) (e : n.α → ℤ) (p : EmbeddingReturn X.B.D) (a b : X.ι → ℂ) :
    (M5.ReturnSlot.mk n (SeedCategory.regauge X g e) p a b).read =
      (M5.ReturnSlot.mk n X p a b).read := rfl

end SectionConjecture.LogBound.SeedEstimates

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid
open scoped Classical

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace PairRequest

variable (q : PairRequest B E)

/-- The chart to match before choosing either angle of the spin. -/
def slotAt (p : EmbeddingReturn E.1) : M5.ReturnSlot :=
  ⟨q.n, q.Y, q.mark p, Pi.single q.axis (q.D.1.eval (q.chain.back p).y q.slope), 0⟩

/-- The primitive entry of the ordinary table fed to `Emission.play`. -/
def sampleAt (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1) :
    ℂ → ℝ → Smooth q.frame.α :=
  (M5.grade q.w q.f q.axis q.slope ℓ (q.chain.back p)).mark

theorem slotAt_read (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1) (s : ℂ) (α : ℝ) :
    (q.slotAt p).read s (M5.phase ℓ α) (M5.turn ℓ α) =
      (⟨q.frame, q.sampleAt ℓ p s α⟩ : Σ k : FI, Smooth k.α) := by
  have e : q.slotAt p = M5.returnSlot (M5.grade q.w q.f q.axis q.slope ℓ (q.chain.back p)) :=
    (M5.returnSlot_grade q.w q.f q.axis q.slope ℓ (q.chain.back p)).symm
  rw [e]
  rfl

/-- One entry for `Requests.Emission.correct`. Both arms use the arrival
in this slot, and the phase equalities are the ones of `M5.seated_spins`. -/
theorem Data.realizes_sampleAt (ℓ : ℕ → PrescribedBranch ℂ) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : q.Data u measured pk L) (c : Ctr) (l : L c) (p : ★(EmbeddingReturn E.1)),
      ☆((M5.ReturnSlot.mk ⬡(a.i) ⬡(a.family) ⬡(a.chart.step c l)
        ⬡(a.chart.a c l) ⬡(a.chart.b c l)).read = (q.slotAt p).read) →
      ∀ (i : ★ℕ) (θ : ★Spin) {β : ★ℝ} (h : S.Phase β),
      h.s = ☆(swirl ((ℓ i).S true) θ) →
      h.sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      h.turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      a.leaf.RealizesAt c l h (n := q.frame)
        ☆(q.sampleAt (ℓ i) p (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)) := by
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a c l p same i θ β h hs sector turn
  let m := ixOf a.leaf.ν.J
  let y : Scale.Sm m := a.leaf.note c l h
  have read : ☆((⟨m, y⟩ : Σ k : FI, Smooth k.α) =
      M5.ReturnSlot.read ⟨⬡(a.i), ⬡(a.family), ⬡(a.chart.step c l),
        ⬡(a.chart.a c l), ⬡(a.chart.b c l)⟩ ⬡(h.s) ⬡(h.sector) ⬡(h.turn)) :=
    ‡M5.read_on_return (i := a.i) (X := a.family) (a.chart.step c l)
      (a.chart.a c l) (a.chart.b c l) h.s h.sector h.turn
  change ☆((⟨m, y⟩ : Σ k : FI, Smooth k.α) =
    ⟨q.frame, ⬡(☆(q.sampleAt (ℓ i) p (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)))⟩)
  transfer +merge [read, same, hs, sector, turn]
  rw [read, same, hs, sector, turn]
  exact q.slotAt_read _ _ _ _

end PairRequest
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
