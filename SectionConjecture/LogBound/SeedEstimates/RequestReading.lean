import SectionConjecture.LogBound.SeedEstimates.PrimitiveBridge

/-!
# The sampled request list on one return

All requests are evaluated at the same return of the final desk
and the same phase. The actual assembly is applied before the
sample is identified with a state at a seat.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid
open scoped Classical

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

def samplesAt (q : Requests.{z,v} B E s) (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn E.1)
    (z : ℂ) (α : ℝ) : q.Samples :=
  fun j => (q.ask j).sampleAt ℓ p z α

def Emission.atReturn (a : q.Emission) (ℓ : PrescribedBranch ℂ)
    (p : EmbeddingReturn E.1) (z : ℂ) (α : ℝ) : Smooth s.n.α :=
  a.play (q.samplesAt ℓ p z α)

/-- The slot equalities compare the two directions and the displaced mark.
No choice of lift is made in the induction through the expression. -/
theorem Emission.realizes (r : q.Emission) (ℓ : ℕ → PrescribedBranch ℂ) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ j, (q.ask j).Data u measured pk L) (c : Ctr) (l : L c)
      (p : ★(EmbeddingReturn E.1)),
      (∀ j, ☆((M5.ReturnSlot.mk ⬡((a j).i) ⬡((a j).family) ⬡((a j).chart.step c l)
        ⬡((a j).chart.a c l) ⬡((a j).chart.b c l)).read = ((q.ask j).slotAt p).read)) →
      ∀ (i : ★ℕ) (θ : ★Spin) {β : ★ℝ} (h : S.Phase β),
      h.s = ☆(swirl ((ℓ i).S true) θ) →
      h.sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      h.turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      (q.run a).RealizesAt c l h (n := s.n)
        ☆(r.atReturn (ℓ i) p (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)) := by
  have every := Filter.eventually_all.mpr fun j =>
    PairRequest.Data.realizes_sampleAt (q.ask j) ℓ
  have pick (j : q.Slot) : ∀ᵂ M, ∀ (i : ★ℕ) (p : ★(EmbeddingReturn E.1)) (θ : ★Spin),
      let y := ☆(q.samplesAt (ℓ i) p (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ))
      ☆((q.ask j).sampleAt (ℓ i) p (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)) =
        ☆(y j) := by
    eventually M =>
    intro i p θ y
    dsimp only [y]
    transfer +merge
    rfl
  have picks := Filter.eventually_all.mpr pick
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a c l p matchSlot i θ β h hs sector turn
  let y := ☆(q.samplesAt (ℓ i) p (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ))
  have read : ∀ j, (a j).leaf.RealizesAt c l h (n := (q.ask j).frame) ☆(y j) := by
    intro j
    exact (‡every j (a j) c l p (matchSlot j) i θ h hs sector turn).congr (‡picks j i p θ)
  apply (‡r.correct a c l h y read).congr
  dsimp only [y]
  transfer +merge
  rfl

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
