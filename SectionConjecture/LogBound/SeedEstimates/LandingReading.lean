import SectionConjecture.LogBound.SeedEstimates.LandedRealizes

/-!
# The emitted sample on the diagonal return

At each code use the same ordered assembly as the reference, now
reading every slot on the one specified displaced return.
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

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

/-- The slot equalities compare the two directions and the displaced mark.
No choice of lift is made in the induction through the expression. -/
theorem Assembly.realizes_at_landing {r : q.Emission} (f : Assembly q r) (ℓ : ℕ → PrescribedBranch ℂ) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ j, (q.ask j).Data u measured pk L) {π : S.Pick} {A : Type w}
      (t : ∀ j, LandingChart (a j).lift π A) (l : A)
      (p : ★(EmbeddingReturn E.1)),
      (∀ j, ☆((M5.ReturnSlot.mk ⬡((a j).i) ⬡((a j).family) ⬡((t j).step l)
        ⬡((t j).a l) ⬡((t j).b l)).read = ((q.ask j).slotAt (atLanding p)).read)) →
      ∀ (i : ★ℕ) (θ : ★Spin) {β : ★ℝ} (h : S.Phase β),
      h.s = ☆(swirl ((ℓ i).S true) θ) →
      h.sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      h.turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      (f.landed (fun i => (t i).data)).RealizesAt () l h (n := s.n)
        ☆(r.atReturn (ℓ i) (atLanding p) (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)) := by
  have every := Filter.eventually_all.mpr fun j =>
    PairRequest.Data.landing_sample (q.ask j) ℓ
  have pick (j : q.Slot) : ∀ᵂ M, ∀ (i : ★ℕ) (p : ★(EmbeddingReturn E.1)) (θ : ★Spin),
      let y := ☆(q.samplesAt (ℓ i) (atLanding p) (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ))
      ☆((q.ask j).sampleAt (ℓ i) (atLanding p) (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)) =
        ☆(y j) := by
    eventually M =>
    intro i p θ y
    dsimp only [y]
    transfer +merge
    rfl
  have picks := Filter.eventually_all.mpr pick
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a π A t l p matchSlot i θ β h hs sector turn
  let y := ☆(q.samplesAt (ℓ i) (atLanding p) (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ))
  have read : ∀ j, (t j).data.RealizesAt () l h (n := (q.ask j).frame) ☆(y j) := by
    intro j
    exact (‡every j (a j) (t j) l p (matchSlot j) i θ h hs sector turn).congr (‡picks j i p θ)
  apply (‡f.landed_realizes (fun j => (t j).data) l h y read).congr
  dsimp only [y]
  transfer +merge
  rfl

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
