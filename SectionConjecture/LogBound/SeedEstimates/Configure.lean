import SectionConjecture.LogBound.SeedEstimates.WireRates

/-!
# From the common rates to the two wire tests

Proof-SeedSquare §4. Use the numerical comparisons at the selected
mode on any of the issued programs with the specified static budget.
Only the field inputs and the two geometric comparisons use its
particular marks and phases.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.Program

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open scoped Grid Alphabet

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

variable [OriginalSpaceLaws] {k η J ε : ℝ} {a : ThermalData k}
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    (v : Program k η J ε)
    {song : Spin → BlockStates v.ι v.R a.c.fuel.A}
    {L M : ℕ} {D δ : ℝ}
    (ha : wireAmplitude v.ι v.N J v.temp ≤ v.A)

local notation "bill" => v.budget.wireCost (T := v.temp) ha L D M

/-- On a paid entry, it remains to check the prescribed field
and to compare the actual signal with the two geometries. -/
def configure (hJ : 0 ≤ J) (ready : Ready k v.m v.p)
    (paid : (bill).Paid a.c.fuel η δ)
    (order : v.ℓ.S true ≤ v.ℓ.S false)
    (pos : 0 < M) (high : v.ℓ.S false ≤ M * k)
    (rate : v.P.cutback v.d ≤ M)
    (degree : v.ℓ.d = v.P.e)
    (cover : ↑v.o.2.1 ⊆ Set.range v.φ)
    (air : v.P.Aired v.σ v.ℓ.S)
    (loops : ∀ z θ, ∃ u : AverageRule a.c.fuel η (v.p.M v.ι z) (v.p.M v.ι z),
      Nonempty (CalibratedSides.Pair
        (register v.ℓ v.place v.gates I song J v.temp.width z) θ v.temp L D (bill).e δ u) ∧
      ∀ n, ∀ᶠ i in a.c.pod.b.U, (v.mesh z).signalAt v.σ v.ℓ.S θ
        (TensorBand.span n) i (TensorBand.tone k η n i) = (u n i).val)
    (vertical : ∀ z, Adapter.volume (band v.ι v.p z) J v.temp.width k ≠ 0 →
      Adapter.Sight (band v.ι v.p z) (k := k) η J v.temp.width
        ((v.mesh z).signalAt v.σ v.ℓ.S) (2 * (4 * (v.A+1) * (bill).e))) :
    v.Calibration a I song where
  H := wireBound v.ι v.N J
  e := (bill).e
  δ := δ
  D := D
  L := L
  M := M
  field := ⟨⟨a.c.large, paid.pos, paid.unit, order, pos, high⟩, rate, degree, cover, air⟩
  cost := paid.cost
  pos := hJ
  small := paid.pos
  ready := ready
  room := paid.room
  height := le_max_left ..
  size := wireWidth ready.one ready.plan
  amplitude := (Real.sqrt_le_iff.mp ha).1
  bound := (Real.sqrt_le_iff.mp ha).2
  positive := (bill).positive
  unit := (v.budget.calibration (Real.sqrt_le_iff.mp ha).1).choose_spec.2.1
  tiny := (v.budget.calibration (Real.sqrt_le_iff.mp ha).1).choose_spec.2.2
  balance := paid.balance
  loops := loops
  vertical := vertical

end
end SectionConjecture.LogBound.SeedEstimates.Program
