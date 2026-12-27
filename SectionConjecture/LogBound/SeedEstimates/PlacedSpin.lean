import SectionConjecture.LogBound.SeedEstimates.GradeSlot

/-!
# Reading the marked grade in its ordered coordinates

Unpack the two index equalities at a seat. The ordinary comparison
retains the whole smooth sample, including the marking.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Wire Wire.Register HodgeState ArchSlice Transport.PeriodCalibration Active
open Active.Stage
open scoped Grid Alphabet

open Availability Matrix PadCalculus ValuedLattice ScalarCopy.Labels
open JointPlan.ProbeProducts JointPlan.Centres
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation hiding ht Maps
open MarkedSystems FormalFlags
open OrdinaryTree LeafSeat

variable [Tangent.Current] {B : Type} {n : B → Type} [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type}
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → Displaced.Grade (n b))
    (ℓ : ℕ → PrescribedBranch ℂ)

/-- Inspect the original seat in its own smooth-state coordinates. -/
theorem placed_spinFlags_iff
    {band : ℕ → Region} {m : FI} (p : LeafSeat (fun b => FI.of (n b × n b)) R band m) :
    ∀ᵂ M, ∀ {j : Ix} (hj : j = ☆m) (i : ★ℕ) (ν : ★(N i)) (θ : ★Spin)
      (y : Scale.Sm j),
      placed hj p i ☆(spinFlags g ℓ i ν θ) = y ↔
        ☆((⟨j, y⟩ : Σ k : FI, Smooth k.α) = ⟨FI.of (n p.block × n p.block),
          (g i ν p.block (band i) (p.grade i)).mark (swirl ((ℓ i).S true) θ)
            (rootAngle (ℓ i) θ)⟩) := by
  obtain ⟨b, rfl, u⟩ := p
  eventually M =>
  intro j hj i ν θ y
  subst j
  simp only [placed, eq_mp_eq_cast, cast_eq, smooth]
  transfer
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  exact eq_comm

/-- The actual grade with its ordered return, compared before any finite change.
Only the values of the sector and the turn at the sampled angle are used. -/
theorem placed_spinFlags
    {band : ℕ → Region} {m : FI} (p : LeafSeat (fun b => FI.of (n b × n b)) R band m) :
    ∀ᵂ M, ∀ [IndexWorld M] {k : Ix} [Finite k.E] {X : EstimateFamily k}
      (hj : ixOf (k.E × k.E) = ☆m) (i : ★ℕ) (ν : ★(N i))
      (u : X.Step) (a b : X.Slope),
      ☆(ReturnSlot.mk k X u a b = returnSlot (g i ν p.block (band i) (p.grade i))) →
      ∀ (θ : ★Spin) {S : Transport.Scale} {β : ★ℝ} (h : S.Phase β),
      h.s = ☆(swirl ((ℓ i).S true) θ) →
      h.sector = ☆((g i ν p.block (band i) (p.grade i)).phase ⬡(h.s) (rootAngle (ℓ i) θ)) →
      h.turn = ☆((g i ν p.block (band i) (p.grade i)).turn ⬡(h.s) (rootAngle (ℓ i) θ)) →
      placed hj p i ☆(spinFlags g ℓ i ν θ) = Displaced.pairSeed (i := k.E)
        ☆(X.note u a ⬡(h.s) ⬡(h.sector) ⬡(h.turn))
        ☆(X.note u b ⬡(h.s) ⬡(h.sector) ⬡(h.turn)) := by
  eventually M =>
  intro _ k _ X hj i ν u a b same θ S β h hs sector turn
  apply (‡(placed_spinFlags_iff g ℓ p) hj i ν θ _).mpr
  have read := ‡read_on_return u a b h.s h.sector h.turn
  dsimp only at read
  transfer +merge [read, same, hs, sector, turn]
  rw [read, same, sector, turn, hs]
  rfl

end SectionConjecture.LogBound.SeedEstimates.M5
