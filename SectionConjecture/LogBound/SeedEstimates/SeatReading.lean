import SectionConjecture.LogBound.SeedEstimates.StepEnds
import SectionConjecture.LogBound.SeedEstimates.IssuedColumn
import SectionConjecture.LogBound.SeedEstimates.PageMirror
import SectionConjecture.LogBound.SeedEstimates.SelectsNote

/-!
# The prescribed grade of a measured leaf

Trmark 298–318 and 372–378. Read the selected grade on the original
sheet. The shift acts at that same grade in every occurrence and
must carry the issued column to the arithmetic return at turn zero.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena
open GeometricTree MatrixApprox LeafSeat
open DigitWindows (copP)
open scoped LaurentSeries Alphabet Grid

universe z w

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {P : Type w} [Core.Fits.{w}]
    {band : P → Region} {i : FI} (s : LeafSeat I R band i)

/-- Change only the presentation of the two input registers. -/
private theorem seat_inputs [M : World] {a : ★ Arena} {t : Temp} {L : Type}
    {u : Ix} (hu : u = ☆i) (π : ★P) (W : Sheet a)
    (f : L → ★(HodgeState.Flags (cols I) R))
    (sel : ∀ j, s.seedSource π t.width (song W (f j)) = readout W (cut band π) (s.smooth π (f j)))
    (H : ∀ A : Wire, (L → A.Register a) → Prop)
    (h : H _ (fun j => (hot a t ((cut band π).wire u)).pack
      (readout W (cut band π) (placed hu s π (f j))))) :
    H _ (fun j => s.source π t (song W (f j))) := by
  subst u
  simp only [LeafSeat.source, sel]
  exact h

set_option maxHeartbeats 400000 in
/-- The measured page uses the same issued reset and the same seat shift
as the action on the original two-block wire. -/
theorem LeafSeat.plan_reading :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}
      {Ctr : Type z} {Tag : Type} {pk : Ctr → S.Pick} {ν : FuelNode S Tag}
      {Φ : NodeFrames S Ctr} {Z : CentreMatrix S Ctr} {d q m : ℕ},
      q ≤ m → centreCosts pk Φ Z ν.Y ν.G ν.E m →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} (o : OrientationData S.k β a d)
        (width : rig.width = t.width) (π : ★P), t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin m) (cut band π) →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (f : L → ★(HodgeState.Flags (cols I) R)) (e : i.α ≃ ν.J)
        (index : ixOf ν.J = ☆i),
      BettiNode ν.Y (pk c) →
      (∀ j, ∃ A, NoteAt pk (diagonalNode ν (Z c ν.Y)) (fun y => Φ y ν.Y ν.G ν.E)
        d q c w (ph j) (placed index s π (f j)) A) →
      ∀ (shift : ★(∀ b (K : Region), R b K.len → GL (I b).α ℤ_[2]))
        (F : ★(Matrix i i ℤ_[2])) (p : ★(GL i.α ℤ_[2])),
      ☆((s.seatShift shift π).val * F = p.val) →
      PlanStep (b := o.toRegisterModel.recast t width) o.meter (cut band π) e 1 p
        (X := ☆(pageWire i (band π)))
        ☆((AddMonoidHom.id (Band.regionWire (band π) i).W).prodMap
          (copP (band π) (s.seatShift shift π).val))
        ☆(((M5.FiniteDiagram.single (Band.regionWire (band π) i)).col
          (C := Band.regionWire (band π) i) (copP (band π) F)).holds)
        (fun j => s.source π t (song o.W (f j)))
        (fun j => bettiCase (atCentre ν.Y (Z c ν.Y)) (Φ c ν.Y ν.G ν.E (ph j).s)
          ν.E ⟨pk c, β, w, ph j⟩)
        (fun j => ν.Y.across (pk c) (ph j).turn (pk c) 0) := by
  have sel := s.selectsNote
  unfold SelectsNote at sel
  eventually M =>
  intro _ _ S Ctr Tag pk ν Φ Z d q m hm co a t β o width π lo warm wide c w L ph f e index
    node notes shift F p hp
  obtain ⟨u, hu⟩ : ∃ u : iGL ℤ_[2] ν.J,
      ☆((⟨⬡(ixOf ν.J), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) := by
    transfer +merge [index]
    cases index
    exact ⟨_, rfl⟩
  let D : ★(GL i.α ℤ_[2]) := ☆(s.seatShift shift π)
  have eq : ☆(D.val * F = p.val) := by
    unfold D
    transfer +merge [hp]
    assumption
  obtain ⟨A, same, read⟩ := ‡(NoteAt.issued_column i) (ν := ν) (Z := Z) (Φ := Φ) hm co
    o width lo warm wide c w ph _ node notes u p D F hu eq
  have seat := ‡(PlanStep.leaf i) (f := F) (d₀ := D) e hu same read
  refine seat_inputs s index π o.W f (fun j => ‡sel π o.W (f j) t.width)
    (fun _ x => PlanStep (b := o.toRegisterModel.recast t width) o.meter (cut band π) e 1 p
      (X := ☆(pageWire i (band π)))
      ☆((AddMonoidHom.id (Band.regionWire (band π) i).W).prodMap
        (copP (band π) (s.seatShift shift π).val))
      ☆(((M5.FiniteDiagram.single (Band.regionWire (band π) i)).col
        (C := Band.regionWire (band π) i) (copP (band π) F)).holds)
      x _ _) ?_
  refine ‡(PlanStep.compiled i) seat ?_ ?_ ?_
  · unfold pageWire cut
    transfer +merge
    rfl
  · unfold SameHom cut D
    transfer +merge
    rfl
  · unfold cut
    transfer +merge
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
