import SectionConjecture.LogBound.TateSeeds.Install
import SectionConjecture.LogBound.SeedEstimates.DiskChange
import SectionConjecture.LogBound.SeedEstimates.PreparedInputs

/-!
# Issuing a preparation and its arithmetic gates together

Pojoin lines 19–37 and Proof-SeedSquare §4. A preparation is
specified on its actual sampled page. The wire tests will use the
signal of the very mesh that supplies the gate evaluation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open scoped Grid Alphabet

/-- A marked seed plan at the issued common depth and accuracy.
The arithmetic parameter fixes the moving mode count simultaneously
over the retained markings. It can vary for the scalar plans. -/
structure Program (k η J ε : ℝ) where
  B : Type
  [labels : Fintype B]
  ι : B → Type
  [finite : ∀ z, Finite (ι z)]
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
  K : Type
  [field : Field K]
  [number : NumberField K]
  ℓ : PrescribedBranch K
  φ : K →+* qbar
  σ : qbar →+* ℂ
  P : Pool
  o : Extras
  d : ℕ
  mesh : MarkedMesh ι p P o d

attribute [instance] Program.labels Program.finite Program.alphabet Program.group
  Program.field Program.number

namespace Program

variable {k η J ε : ℝ} (v : Program k η J ε)

/-- The issued preparation is on the plan's own seating, with
the simultaneous invoice fixed at this accuracy. -/
abbrev prep := v.budget.invoice.order k v.m v.p

/-- The coefficient embedding used throughout installation. -/
abbrev place := v.σ.comp v.φ

/-- The entire price cloud before picking a cast. -/
abbrev gates := v.mesh.gates v.φ k η


variable [OriginalSpaceLaws] [Arena.Facts] {a : ThermalData k}
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

/-- The common arithmetic conditions and the two geometric tests
on the same wire signal. The phases and the vertical tests see the
same matrices at each index, before the passage to the limit. -/
structure Calibration (a : ThermalData k) (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (song : Spin → BlockStates v.ι v.R a.c.fuel.A) where
  H : ℝ
  e : ℝ
  δ : ℝ
  D : ℝ
  L : ℕ
  M : ℕ
  field : v.P.TestedData v.o v.d k η v.σ v.φ v.ℓ M
  cost : MarkedMesh.charge M η ≤ min e δ
  pos : 0 ≤ J
  small : 0 < η
  ready : Ready k v.m v.p
  room : v.budget.stage.s ≤ √(Real.log k)
  height : J ≤ H
  size : ∀ z, width (v.p.M v.ι z) ≤ H * Real.log k
  amplitude : 0 ≤ v.A
  bound : max (J ^ 2) ((J + v.temp.width) ^ 2) * H ≤ v.A ^ 2
  positive : 0 < e
  unit : e ≤ 1
  tiny : 264 * (v.A+1) * e ≤ v.budget.τ ^ 2
  balance : Balance a.c.fuel v.temp L D H (e/5) δ η
  loops : ∀ z θ, ∃ u : AverageRule a.c.fuel η (v.p.M v.ι z) (v.p.M v.ι z),
    Nonempty (CalibratedSides.Pair
      (register v.ℓ v.place v.gates I song J v.temp.width z) θ v.temp L D e δ u) ∧
    ∀ n, ∀ᶠ i in a.c.pod.b.U, (v.mesh z).signalAt v.σ v.ℓ.S θ
      (TensorBand.span n) i (TensorBand.tone k η n i) = (u n i).val
  vertical : ∀ z, Adapter.volume (band v.ι v.p z) J v.temp.width k ≠ 0 →
    Adapter.Sight (band v.ι v.p z) (k := k) η J v.temp.width
      ((v.mesh z).signalAt v.σ v.ℓ.S) (2 * (4 * (v.A+1) * e))

variable {v} {song : Spin → BlockStates v.ι v.R a.c.fuel.A}

/-- One calibration gives both the continuity for physical
sampling and all comparisons required on the issued register. -/
theorem Calibration.verified (h : v.Calibration a I song) :
    ScaledContinuity a.c v.ℓ v.place v.gates v.prep v.q J v.t ∧
      ∀ z, Tests (register v.ℓ v.place v.gates I song J v.temp.width z)
        I.season.L v.A v.budget.τ := by
  apply v.budget.calibrate h.pos rfl h.small h.ready h.height h.size h.amplitude h.bound
    h.positive h.unit h.tiny h.balance (v.mesh.modulus a h.field)
  exact fun z => ⟨_, _, h.cost, v.mesh.signalAt a h.field z, h.loops z, h.vertical z⟩

end Program
end
end SectionConjecture.LogBound.SeedEstimates
