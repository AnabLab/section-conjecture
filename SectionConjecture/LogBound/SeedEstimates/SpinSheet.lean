import SectionConjecture.LogBound.SeedEstimates.SpinPage
import SectionConjecture.LogBound.SeedEstimates.LabelledLeaf

/-!
# The antidiagonal of the actual grid sheet

Use the same antidiagonal in every grade and retain the two coordinates
of the spin in the flag family read by the page.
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

variable {B : Type} {n : B → Type} [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : ℕ → PrescribedBranch ℂ)

/-- The identification includes the arena because the sheet is dependent on it. -/
def OnSheet [M : World] (i : ★ℕ) (s : Sheet ☆(A i)) : Prop :=
  ☆((⟨A i, fun j => s (j, -j)⟩ : Σ a, ℤ → ComplexState a GridInputs.cap Unit) = ⟨A i, W i⟩)

/-- Sample a whole family of flags using the same pair of angles. -/
def flagsAt (i : ℕ) (ν : N i) (θ : Spin) : HodgeState.Flags n R :=
  fun b K j => g i ν b K j (swirl ((ℓ i).S true) θ) (rootAngle (ℓ i) θ)

theorem spinSong_on_sheet :
    ∀ᵂ M, ∀ (i : ★ℕ) (s : Sheet ☆(A i)), OnSheet W i s → ∀ j : ★(N i) × ★Spin,
      spinSong W g ℓ i j = song (I := fun b => FI.of (n b)) (R := R) s
        ☆(flagsAt g ℓ i ⬡(j.1) ⬡(j.2)) := by
  eventually M =>
  intro i s hs j
  unfold OnSheet at hs
  unfold spinSong atSong song
  transfer +merge [hs]
  obtain ⟨_, h⟩ := Sigma.mk.inj hs
  have hw := eq_of_heq h
  unfold directNotes states
  rw [hw]
  rfl

section Pair

variable [Tangent.Current] (g : ∀ i, N i → ∀ b (K : Region), R b K.len → Displaced.Grade (n b))
    (ℓ : ℕ → PrescribedBranch ℂ)

/-- The prescribed mark of the specified grade, without any additional rotation. -/
def spinFlags (i : ℕ) (ν : N i) (θ : Spin) : HodgeState.Flags (fun b => n b × n b) R :=
  fun b K j => (g i ν b K j).mark (swirl ((ℓ i).S true) θ) (rootAngle (ℓ i) θ)

/-- Read a page consisting of individual pairs with the general flag-family interface. -/
def markGrades (i : ℕ) (ν : N i) (b : B) (K : Region) (j : R b K.len) :
    ℂ → ℝ → Smooth (n b × n b) :=
  (g i ν b K j).mark

theorem flagsAt_markGrades (i : ℕ) (ν : N i) (θ : Spin) :
    flagsAt (markGrades g) ℓ i ν θ = spinFlags g ℓ i ν θ := rfl

end Pair

end SectionConjecture.LogBound.SeedEstimates.M5
