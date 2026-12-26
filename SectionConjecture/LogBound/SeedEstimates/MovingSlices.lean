import SectionConjecture.LogBound.SeedEstimates.IssuedCalibration

/-!
# Calibrating complex slices of the issued moving family

Trcal 62–63 and 114–189. Keep the full wire and its passive arguments
at the chosen embedding. Choose the restricted gates once, before the
replica, and use the same gates for the signal and both geometric tests.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open scoped Grid Alphabet

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {k η J ε G : ℝ} {M : ℕ}

/-- A moving preparation with fixed label and coordinate types. The
branch is complex while the underlying wires retain their algebraic data. -/
structure Moving (ι : B → Type) [∀ z, Finite (ι z)] (k J ε : ℝ) where
  R : B → ℕ → Type
  N : ℕ
  p : Plan R N
  Y : Type
  [alphabet : PeriodBounds.Alphabet Y]
  [group : AddCommGroup Y]
  m : SampleProduct ι R Y
  q : Probe Y
  t : ℝ
  temp : Therm
  A : ℝ
  budget : Budget ι N temp.width J A ε
  amplitude : wireAmplitude ι N J temp ≤ A
  ℓ : PrescribedBranch ℂ
  σ : qbar →+* ℂ
  r : Family ι p ℓ σ

attribute [instance] Moving.alphabet Moving.group

namespace Moving

variable (v : Moving ι k J ε)

/-- The preparation specified by the invoice of this very plan. -/
abbrev prep := v.budget.invoice.order k v.m v.p

/-- One entry in the list of balance demands, retaining the size
charged for the moving family. -/
abbrev bill (L : ℕ) (D : ℝ) (M : ℕ) :=
  v.budget.wireCost (T := v.temp) v.amplitude L D M

/-- The actual two-variable restriction of every issued wire. -/
def slices (price : Priced v.r k G M) (restrict : ∀ z, (v.r z).RestrictionGoal) :
    ∀ z, (v.r z).Slice :=
  fun z => (restrict z ((v.r z).wet_of_room (price.room z))).some

variable [OriginalSpaceLaws] [Arena.Facts] {a : ThermalData k}
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

/-- The marked path and vertical comparisons on the original signals.
The restriction and modulus hypotheses concern the same family. -/
structure Calibration (a : ThermalData k) (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (song : Spin → BlockStates ι v.R a.c.fuel.A) (η G : ℝ) (M : ℕ) where
  L : ℕ
  D : ℝ
  δ : ℝ
  pos : 0 ≤ J
  ready : Ready k v.m v.p
  price : Priced v.r k G M
  paid : (v.bill L D M).Paid a.c.fuel η δ
  restrict : ∀ z, (v.r z).RestrictionGoal
  modulus : ModulusGoal v.r (v.slices price restrict) a η
  loops : ∀ z θ, ∃ u : AverageRule a.c.fuel η (v.p.M ι z) (v.p.M ι z),
    Nonempty (CalibratedSides.Pair
      (register v.ℓ (RingHom.id ℂ) (fleet v.r (v.slices price restrict) k η) I song J
        v.temp.width z) θ v.temp L D (v.bill L D M).e δ u) ∧
    ∀ n, ∀ᶠ i in a.c.pod.b.U, (v.r z).actual θ (TensorBand.span n) i
      (TensorBand.tone k η n i) = (u n i).val
  vertical : ∀ z, Adapter.volume (band ι v.p z) J v.temp.width k ≠ 0 →
    Adapter.Sight (band ι v.p z) (k := k) η J v.temp.width
      (v.r z).actual (2 * (4 * (v.A+1) * (v.bill L D M).e))

variable {v} {song : Spin → BlockStates ι v.R a.c.fuel.A}
  (h : v.Calibration a I song η G M)

/-- The issued complex gates across the whole replica schedule. -/
abbrev Calibration.gates := fleet v.r (v.slices h.price h.restrict) k η

/-- The same price, bill and path comparisons yield both estimates
used in the disk installation. -/
theorem Calibration.verified :
    ScaledContinuity a.c v.ℓ (RingHom.id ℂ) h.gates v.prep v.q J v.t ∧
      ∀ z, Tests (register v.ℓ (RingHom.id ℂ) h.gates I song J v.temp.width z)
        I.season.L v.A v.budget.τ :=
  h.price.configure (v.slices h.price h.restrict) v.budget v.amplitude h.pos h.ready
    h.paid h.modulus h.loops h.vertical

end Moving
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
