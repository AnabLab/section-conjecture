import SectionConjecture.LogBound.SeedEstimates.PlacedLanding

/-!
# At one occupied seat on a displaced fibre

Allow arbitrary reference labels, including an empty type. At this
centre one local chart suffices for all sectors and turns. The original
gauge and active flag still appear in the measured note.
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

universe z v w v'

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

omit [Tangent.Current] in
private theorem install_landing [M : World] [Arith M] [AutWorld M] [BandRules M]
    {S : Transport.Scale} {Ctr : Type z} {L : Type w} {pk : Ctr → S.Pick}
    {a : LeafData S Unit (fun _ => L)} {k q Q : ℕ} {c : Ctr} {l : L}
    {β : ★ℝ} {w : β ∈ Set.Icc S.b₀ S.b₁} {h : S.Phase β}
    (u : a.SelectedNote (fun _ => pk c) k q () l w h) (le : q ≤ Q)
    {Tag : Type} (tag : Tag) (Φ : LeafFrame Ctr (a.node tag))
    (flag : Φ c h.s = a.flag () h.s) (y : Scale.Sm (ixOf (a.node tag).J))
    (e : y = a.note () l h) :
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

/-- Install the actual selected note in the labelled table. -/
theorem note_landing {r : q.Emission} (f : Assembly q r)
    (assign : Assigned g ℓ (fun i ν => atLanding (p i ν)) t r)
    {Tag : Type} (tag : Tag) {Q : ℕ} (le : q.exponent ≤ Q) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ j, (q.ask j).Data u measured pk L)
      {C : Type v'} (π : C → S.Pick) (c : C) {D : Type w}
      (z : ∀ j, LandingChart (a j).lift (π c) D) (l : D),
      let y := f.landed fun j => (z j).data
      ∀ (N : FuelNode S Tag), y.node tag = N →
      ∀ (hj : ixOf N.J = ☆m) (i : ★ℕ) (ν : ★(A i)),
      (∀ j, ☆((M5.ReturnSlot.mk ⬡((a j).i) ⬡((a j).family) ⬡((z j).step l)
        ⬡((z j).a l) ⬡((z j).b l)).read = ((q.ask j).slotAt (atLanding ⬡(☆(p i ν)))).read)) →
      ∀ (θ : ★Spin) {β : ★ℝ} (h : S.Phase β),
      h.s = ☆(swirl ((ℓ i).S true) θ) →
      h.sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      h.turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ)) →
      ∀ {b : ★Arena} {k : ℕ} (_o : OrientationData S.k β b k),
      Limited S.C → 2 * ((k + 3 : ℕ) : ★ℝ) ≤ S.C →
      ∀ (w : β ∈ Set.Icc S.b₀ S.b₁) (Φ : LeafFrame C N),
        HEq (Φ c h.s) (y.flag () h.s) →
        NoteAt π N Φ k Q c w h (placed hj t i ☆(M5.flagsAt g ℓ i ν θ)) 1 := by
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a C π c D z l y N' eq
  subst N'
  intro hj i ν same θ β h hs sector turn b k o lim depth w Φ flag
  have note := ‡f.on_chart a z l w h o lim depth
  exact install_landing note.2.2 le tag Φ (eq_of_heq flag) _
    (‡(placed_landing g ℓ p t f assign) a z l hj i ν same θ h hs sector turn)

end Requests.Emission
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
