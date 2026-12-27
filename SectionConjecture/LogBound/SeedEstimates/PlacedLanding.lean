import SectionConjecture.LogBound.SeedEstimates.LandingReading
import SectionConjecture.LogBound.SeedEstimates.AssignedSample
import SectionConjecture.LogBound.SeedEstimates.LandingInputs

/-!
# The table entry at one displaced centre

The table uses the diagonal return for every actual label. The seat
has the ordinary rank of the corresponding input. The equality uses
the specified match to the displaced chart.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

universe z v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

namespace Requests.Emission

variable {T : Type} {n : T → Type} [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : T → ℕ → Type} {band : ℕ → Region} {m : FI} {A : ℕ → Type}
    (g : ∀ i, A i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (p : ∀ i, A i → EmbeddingReturn E.1)
    (t : LeafSeat (fun b => FI.of (n b)) R band m)

/-- Read the entire product at its assigned place. -/
theorem placed_landing {r : q.Emission} (f : Assembly q r)
    (assign : Assigned g ℓ (fun i v => atLanding (p i v)) t r) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ j, (q.ask j).Data u measured pk L) {π : S.Pick} {D : Type w}
      (z : ∀ j, LandingChart (a j).lift π D) (l : D)
      (hj : ixOf (f.landed (fun i => (z i).data)).ν.J = ☆m) (i : ★ℕ) (ν : ★(A i)),
      (∀ j, ☆((M5.ReturnSlot.mk ⬡((a j).i) ⬡((a j).family) ⬡((z j).step l)
        ⬡((z j).a l) ⬡((z j).b l)).read = ((q.ask j).slotAt (atLanding ⬡(☆(p i ν)))).read)) →
      ∀ (θ : ★Spin) {β : ★ℝ} (h : S.Phase β),
      h.s = ☆(swirl ((ℓ i).S true) θ) →
      h.sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      h.turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      placed hj t i ☆(M5.flagsAt g ℓ i ν θ) = (f.landed (fun i => (z i).data)).note () l h := by
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a π D z l hj i ν same θ β h hs sector turn
  let y := ☆(r.atReturn (ℓ i) (atLanding (p i ν)) (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ))
  have e : ☆((⟨FI.of (n t.block), g i ν t.block (band i) (t.grade i)
      (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)⟩ : Σ k : FI, Smooth k.α) = ⟨s.n, y⟩) := by
    dsimp only [y]
    transfer +merge
    exact assign _ _ _ _
  apply (‡(M5.placed_flagsAt_sample_iff g ℓ t s.n) hj i ν θ _ y e).mpr
  apply (‡(f.realizes_at_landing ℓ) a z l ☆(p i ν) same i θ h hs sector turn).congr
  dsimp only [y]
  transfer +merge
  rfl

end Requests.Emission
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
