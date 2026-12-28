import SectionConjecture.LogBound.SeedEstimates.AtLift

/-!
# The issued pattern at the measured landing

Trmark 298–318 and 372–378, trwindow 92–116. Fix the pair of charts
before choosing the embedding. A choice valid after observing the
landing would not suffice to recover the ordered preparation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard HodgeState ArchSlice Transport.PeriodCalibration Active Active.Stage
open scoped Grid Alphabet

universe u

/-- The test inside `AdmitsAt`, for a given issued pattern and disk.
Only the disk is to be chosen on observing the landing. -/
def AdmitsUsing {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : Λ → PairedData}
    (page : ∀ l, BlockPage n R (sh l) (data l))
    (b : CentralBand) (w : ℕ) (D : FI)
    {A : Arena} (W : ℤ → ComplexState A GridInputs.cap Unit)
    {N : Type} (g : N → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : PrescribedBranch ℂ) (C' ε κ : ℝ)
    (Pt : A (Band.regionWire (b.band w) D).X)
    (φ : DigitWindows.Pattern (r.stdWire (b.preimage w) data).X
      (Band.regionWire (b.preimage w) D).X)
    (y : ℂ → A (Band.regionWire (b.band w) D).X) : Prop :=
  let root := r.page (b.preimage w) page
  (∀ ν, SpecAt GridInputs.cap.width (w ^ 2 : ℕ) (ℓ.S true) C' (ε / 32)
    (fun z α => (SamplePages.moving b w D root.blocks (φ.pre root.order)).sample
      GridInputs.cap.width (fun a K j => recenter (g ν a K j z α) W K))
    y (Set.range (rootAngle ℓ))) ∧
    dist (y 0) Pt ≤ κ * √(Real.log (w ^ 2 : ℕ))

end SectionConjecture.LogBound.SeedEstimates.M5
