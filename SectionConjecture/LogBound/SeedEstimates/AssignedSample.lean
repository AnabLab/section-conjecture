import SectionConjecture.LogBound.SeedEstimates.RequestReading
import SectionConjecture.LogBound.SeedEstimates.PlacedFlags

/-!
# Matching an ordered sample with its assigned grade

The table and the match are ordinary data. The marked return may vary
with the label but is fixed before choosing the two angles.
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

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

namespace Requests.Emission

variable {T : Type} {n : T → Type} [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : T → ℕ → Type} {band : ℕ → Region} {m : FI} {A : ℕ → Type}
    (g : ∀ i, A i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (p : ∀ i, A i → EmbeddingReturn E.1)
    (t : LeafSeat (fun b => FI.of (n b)) R band m)

/-- The assigned entry was computed by this expression with these returns. -/
def Assigned (r : q.Emission) : Prop :=
  ∀ i (ν : A i) z α,
    (⟨FI.of (n t.block), g i ν t.block (band i) (t.grade i) z α⟩ : Σ k : FI, Smooth k.α) =
      ⟨s.n, r.atReturn (ℓ i) (p i ν) z α⟩

/-- Read the entire product at its assigned place. -/
theorem placed_eq {r : q.Emission} (assign : Assigned g ℓ p t r) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ j, (q.ask j).Data u measured pk L) (c : Ctr) (l : L c)
      (hj : ixOf (q.run a).ν.J = ☆m) (i : ★ℕ) (ν : ★(A i)),
      (∀ j, ☆((M5.ReturnSlot.mk ⬡((a j).i) ⬡((a j).family) ⬡((a j).chart.step c l)
        ⬡((a j).chart.a c l) ⬡((a j).chart.b c l)).read = ((q.ask j).slotAt ⬡(☆(p i ν))).read)) →
      ∀ (θ : ★Spin) {β : ★ℝ} (h : S.Phase β),
      h.s = ☆(swirl ((ℓ i).S true) θ) →
      h.sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      h.turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      placed hj t i ☆(M5.flagsAt g ℓ i ν θ) = (q.run a).note c l h := by
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a c l hj i ν same θ β h hs sector turn
  let y := ☆(r.atReturn (ℓ i) (p i ν) (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ))
  have e : ☆((⟨FI.of (n t.block), g i ν t.block (band i) (t.grade i)
      (swirl ((ℓ i).S true) θ) (M5.rootAngle (ℓ i) θ)⟩ : Σ k : FI, Smooth k.α) = ⟨s.n, y⟩) := by
    dsimp only [y]
    transfer +merge
    exact assign _ _ _ _
  apply (‡(M5.placed_flagsAt_sample_iff g ℓ t s.n) hj i ν θ _ y e).mpr
  apply (‡(r.realizes ℓ) a c l ☆(p i ν) same i θ h hs sector turn).congr
  dsimp only [y]
  transfer +merge
  rfl

end Requests.Emission
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
