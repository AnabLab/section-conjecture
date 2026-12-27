import SectionConjecture.LogBound.SeedEstimates.AssignedSample
import SectionConjecture.LogBound.SeedEstimates.RequestCost

/-!
# The measured note at a composite seat

The analytic note uses the selected lift. Its equality to the entry in
the page is established in the same smooth frame before recentering.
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

omit [Tangent.Current] in
private theorem install [M : World] [Arith M] [AutWorld M] [BandRules M]
    {S : Transport.Scale} {Ctr : Type z} {L : Ctr → Type v} {pk : Ctr → S.Pick}
    {a : LeafData S Ctr L} {k q Q : ℕ} {c : Ctr} {l : L c}
    {β : ★ℝ} {w : β ∈ Set.Icc S.b₀ S.b₁} {h : S.Phase β}
    (u : a.SelectedNote pk k q c l w h) (le : q ≤ Q)
    {Tag : Type} (tag : Tag) (Φ : LeafFrame Ctr (a.node tag))
    (flag : Φ c h.s = a.flag c h.s) (y : Scale.Sm (ixOf (a.node tag).J))
    (e : y = a.note c l h) :
    NoteAt pk (a.node tag) Φ k Q c w h y 1 := by
  simp only [LeafData.SelectedNote, NoteAt, referenceCase, e, flag] at u ⊢
  obtain ⟨reg, frame, cost, moved, active, dormant⟩ := u
  exact ⟨reg, frame, cost.trans (Nat.cast_le.mpr le), moved, active, dormant⟩

namespace Requests.Emission

variable {T : Type} {n : T → Type} [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : T → ℕ → Type} {band : ℕ → Region} {m : FI} {A : ℕ → Type}
    (g : ∀ i, A i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (p : ∀ i, A i → EmbeddingReturn E.1)
    (t : LeafSeat (fun b => FI.of (n b)) R band m)

/-- The cost may be enlarged to a common bound before choosing any
label. Only the flag at the sampled argument needs to agree. -/
theorem note_at {r : q.Emission} (assign : Assigned g ℓ p t r) (read : q.Reads)
    {Tag : Type} (tag : Tag) {Q : ℕ} (le : q.exponent ≤ Q) :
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
      ∀ {b : ★Arena} {k : ℕ} (_o : OrientationData S.k β b k),
      Limited S.C → 2 * ((k + 3 : ℕ) : ★ℝ) ≤ S.C → (∀ c, Nonempty (L c)) →
      ∀ (w : β ∈ Set.Icc S.b₀ S.b₁) (Φ : LeafFrame Ctr ((q.run a).node tag)),
        Φ c h.s = (q.run a).flag c h.s →
        NoteAt pk ((q.run a).node tag) Φ k Q c w h (placed hj t i ☆(M5.flagsAt g ℓ i ν θ)) 1 := by
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a c l hj i ν same θ β h hs sector turn b k o lim depth live w Φ flag
  exact install (‡read.at_lift a c l h o lim depth live w) le tag Φ flag _
    (‡(placed_eq g ℓ p t assign) a c l hj i ν same θ h hs sector turn)

end Requests.Emission
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
