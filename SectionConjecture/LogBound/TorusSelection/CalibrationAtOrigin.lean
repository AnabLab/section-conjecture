import SectionConjecture.LogBound.TorusSelection.CalibrationCentre

/-!
# Choose the calibration at the original point

Read the centre and marked evaluation on the table of the actual order.
Use the resulting windows at the original point on this cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {K : Type} [Field K]

  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] {ε : ℝ}
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedBridge AbelianPanel Filter

attribute [local instance] Clarity.holds
variable [Tangent.Current] [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Algebra K ℂ]
variable {L : Type} [Field L] [CharZero L] [Algebra k L]
    [Algebra L ℂ] [Algebra k ℂ] [IsScalarTower k L ℂ]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) L]
    [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra k K] [Algebra K L]
    [overK : IsScalarTower K L ℂ] [algK : Algebra.IsAlgebraic K L]
    [constK : IsScalarTower k K ℂ]
    [chartK : IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) K]
    [chartL : IsScalarTower (MvPolynomial (Fin f.π.a) U.C.R) K L]
    {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) L)}
    {A : SectorInputs U hh hinj}

    {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (O : MarkedOrigin A)
    (w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n)

variable (P : w.toPlan.B.chart.Pullback l.sectionAtZero)
    [Module.Free (Localization.Away P.d) (P.Cover w.toPlan.B.ring)]
    [Module.Finite (Localization.Away P.d) (P.Cover w.toPlan.B.ring)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover w.toPlan.B.ring)]
    (u₀ : Sol P.zeroPoint (P.Cover w.toPlan.B.ring))

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

set_option maxHeartbeats 400000 in
include overK constK chartK chartL in
/-- All windows, the tests, the precision and the room belong to one band.
Every embedding fixing the desk has a matching mark on this very list. -/
theorem calibration_at_origin (original : w.OriginalAt) (chosen : A.A.Calibrated A.abVar)
    (tests : Set w.display.Ed.1.A) (fin : tests.Finite) (q : ℕ) (room : ℝ) :
    ∃ (cal : StageCalibration w) (g : w.display.Ed.1.E →+* k)
      (marks : Option cal.ι → w.display.Ed.1.Mark),
      cal.tests = tests ∧ cal.q = q ∧ cal.room = room ∧
      cal.Covers O w P u₀ marks g :=
  calibration_on_centre O w w.toPlan.B w.toPlan.δ w.toPlan.m P u₀ original chosen
    w.deskFacts w.toPlan.fibre.down tests fin q room

end
end SectionConjecture.LogBound.TorusSelection.Coverage
