import SectionConjecture.LogBound.TorusSelection.StageRegister

/-!
# One prefix calibration for all references

Trmark 95–119 and 153–220. A single register is chosen after the
windows for the original chart and all references. Its five parameters
stay fixed for every admitted menu at this stage.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ}
  [Algebra K ℂ] {D : Desk Kd} {Nd : Ordinary.Generators (SeedBridge.initialDesk D)}
  {Bt : Ordinary.Tests Nd} {e : Setup l} {ε : ℝ}

open SeedBridge SeedEstimates.CircleSeed.GeometricTree.Ordinary PeriodFlags


variable {src : MarkedSource D (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}


open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres

variable {closed : src.Closed} {a : StageAt e} {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

/-- The windows and their common register in the original flag coordinates. -/
structure StageCalibration (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n) where
  ι : Type
  [fin : Finite ι]
  refs : ι → PreparedTilt.Reference w.display.plan
  tests : Set w.display.Ed.1.A
  win : ∀ i, w.display.IssuedWindow (w.display.prepared.withOriginal refs i) tests
  q : ℕ
  room : ℝ
  band : w.display.BandAt refs win (2 * f.π.a) q room

attribute [instance] StageCalibration.fin

namespace StageCalibration

variable {w : StageOrder (U := U) (K := K) σ ε Bt src closed a n}
    (cal : StageCalibration w)

/-- Coordinates preceding the two flag blocks. -/
abbrev base : StageAt e → FI := fun _ => cal.band.base

/-- Period bound for every issued window. -/
abbrev P : StageAt e → ℕ := fun _ => cal.band.P

/-- Cost of shifts at the common exponent. -/
abbrev energy : StageAt e → ℝ := fun _ => SectorDisplay.shiftEnergy cal.q

/-- Uniform bound on the marker coordinates. -/
abbrev bound : StageAt e → ℝ := fun _ => cal.band.bound

/-- Additional reach for the reference displays. -/
abbrev extra : StageAt e → ℝ := fun _ => cal.band.extra

/-- All parameters come from this very family of windows. -/
theorem issued : w.IssuedPrefix cal.base cal.P cal.energy cal.bound cal.extra :=
  ⟨cal.ι, cal.fin, cal.refs, cal.tests, cal.win, cal.q, cal.room, cal.band,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Size the register after the marks, the tests, the exponent and
the room for the final reference charts have been fixed. -/
def ofWindows (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n)
    {ι : Type} [Finite ι] (refs : ι → PreparedTilt.Reference w.display.plan)
    {tests : Set w.display.Ed.1.A}
    (win : ∀ i, w.display.IssuedWindow (w.display.prepared.withOriginal refs i) tests)
    (q : ℕ) (room : ℝ) : StageCalibration w where
  ι := ι
  refs := refs
  tests := tests
  win := win
  q := q
  room := room
  band := Classical.choice (w.display.band_at refs win (by rw [model_target_dim, two_mul]) q room)

end StageCalibration
end
end SectionConjecture.LogBound.TorusSelection.Coverage
