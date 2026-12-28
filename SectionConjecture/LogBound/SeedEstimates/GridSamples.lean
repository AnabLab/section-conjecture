import SectionConjecture.LogBound.SeedEstimates.IssuedPaths
import SectionConjecture.LogBound.BoundaryCosts.SliceAssembly

/-!
# The calibrated moving sample in transported coordinates

Trcal 62–63, 114–189 and 193–311. Read the smooth family on the
actual circle at the issued power. The grid on the source wires and
the marks used for path comparison are those of the sample itself.
Pull back the entire sample to the geometric disk for the estimate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open HodgeState Transport.PeriodCalibration
open scoped Grid Alphabet

variable {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {k η J ε G : ℝ} {M L : ℕ} {D δ : ℝ}
    (v : Moving ι k J ε)
    [OriginalSpaceLaws] [Arena.Facts] {a : ThermalData k}

variable (W : GridW a v.temp)
    (φ : ℂ → ℝ → ∀ b (K : Region), v.R b K.len → Smooth (ι b))
    (arg : Spin → ℝ)

/-- Read the entire family on the grid in its transported bases. -/
def reads (z : ℂ) (θ : ℝ) : BlockStates ι v.R a.c.fuel.A :=
  fun b K g => recenter (φ z θ b K g) W K

/-- The smooth markings tested by the issued traversals. -/
def marks : HodgeState.Marks ι v.R :=
  fun θ => φ (swirl (v.ℓ.S true) θ) (arg θ)

omit [Arena.Facts] in
/-- The readings used by the actual path calibration are the full
specializations of the disk, with no change of phase. -/
theorem readings :
    Budget.phases (v.ℓ.S true) (v.reads W φ) arg = songs W (v.marks φ arg) := rfl

/-- Read the same sample on the band register, before the reset to
a specific issued frame. Its placement is fixed for the entire disk. -/
def onBand {X : Type} [AddCommGroup X] (e : X ≃+ v.Y) (z : ℂ) (θ : ℝ) :
    a.c.fuel.A X :=
  run e.symm.toEquiv (v.m.sample v.temp.width (v.reads W φ z θ))

omit [Arena.Facts] in
/-- Placing the sample recovers the original moving computation at every
disk parameter and every auxiliary angle. -/
theorem onBand_place {X : Type} [AddCommGroup X] (e : X ≃+ v.Y) (z : ℂ) (θ : ℝ) :
    v.m.sample v.temp.width (v.reads W φ z θ) =
      run e.toEquiv (v.onBand W φ e z θ) :=
  (run_inv (X := a.c.fuel.A) e.symm.toEquiv _).symm

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
