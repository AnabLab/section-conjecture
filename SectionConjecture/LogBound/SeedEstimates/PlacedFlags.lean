import SectionConjecture.LogBound.SeedEstimates.SpinSheet
import SectionConjecture.LogBound.SeedEstimates.SelectsNote

/-!
# Reading the whole smooth sample at a seat

The sample may already be a composite. First compare it in its ordered
frame on the selected band, then take the recentered state of this same
sample on the antidiagonal of the given sheet.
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
    {band : ℕ → Region} {m : FI}

/-- The entire smooth state at the selected grade, before recentering. -/
theorem placed_flagsAt_iff (p : LeafSeat (fun b => FI.of (n b)) R band m) :
    ∀ᵂ M, ∀ {j : Ix} (hj : j = ☆m) (i : ★ℕ) (ν : ★(N i)) (θ : ★Spin)
      (y : Scale.Sm j),
      placed hj p i ☆(flagsAt g ℓ i ν θ) = y ↔
        ☆((⟨j, y⟩ : Σ k : FI, Smooth k.α) = ⟨FI.of (n p.block),
          g i ν p.block (band i) (p.grade i) (swirl ((ℓ i).S true) θ)
            (rootAngle (ℓ i) θ)⟩) := by
  obtain ⟨b, rfl, u⟩ := p
  eventually M =>
  intro j hj i ν θ y
  subst j
  simp only [placed, eq_mp_eq_cast, cast_eq, smooth]
  transfer
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  exact eq_comm

/-- The same test in the output frame of the generated sample. The comparison
of the arithmetic slot with that output is entirely on the ordinary side. -/
theorem placed_flagsAt_sample_iff (p : LeafSeat (fun b => FI.of (n b)) R band m) (r : FI) :
    ∀ᵂ M, ∀ {j : Ix} (hj : j = ☆m) (i : ★ℕ) (ν : ★(N i)) (θ : ★Spin)
      (y : Scale.Sm j) (Y : ★(Smooth r.α)),
      ☆((⟨FI.of (n p.block), g i ν p.block (band i) (p.grade i)
          (swirl ((ℓ i).S true) θ) (rootAngle (ℓ i) θ)⟩ : Σ k : FI, Smooth k.α) = ⟨r, Y⟩) →
      (placed hj p i ☆(flagsAt g ℓ i ν θ) = y ↔
        ☆((⟨j, y⟩ : Σ k : FI, Smooth k.α) = ⟨r, Y⟩)) := by
  eventually M =>
  intro j hj i ν θ y Y h
  rw [‡(placed_flagsAt_iff g ℓ p) hj i ν θ y]
  transfer +merge [h]
  rw [h]

/-- On the given sheet, the seed register is the recentering on the prescribed
band of the same sample tested above, including its binary marking. -/
theorem seedSource_spinSong (p : LeafSeat (fun b => FI.of (n b)) R band m) :
    ∀ᵂ M, ∀ (i : ★ℕ) (s : Sheet ☆(A i)), OnSheet W i s →
      ∀ (t : ★(N i) × ★Spin) (T : ★ℝ),
      p.seedSource i T (spinSong W g ℓ i t) =
        readout s (LeafSeat.cut band i)
          (placed (i := ☆m) rfl p i ☆(flagsAt g ℓ i ⬡(t.1) ⬡(t.2))) := by
  have sel := p.selectsNote
  unfold SelectsNote at sel
  eventually M =>
  intro i s hs t T
  rw [‡(spinSong_on_sheet W g ℓ) i s hs t]
  exact ‡sel i s _ T

end SectionConjecture.LogBound.SeedEstimates.M5
