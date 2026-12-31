import SectionConjecture.LogBound.TorusSelection.StageMarks
import SectionConjecture.LogBound.TorusSelection.OriginalAt
import SectionConjecture.LogBound.SeedEstimates.RegisteredRebase

/-!
# One calibration for the entire marked family

Fix the prescribed origin first. Choose a single finite family of rebases,
including the unmodified columns, and register all their windows together.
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

variable {K' : IntermediateField K ℂ} (B : Centre U (2 * p) K K')
    (δ : w.display.Ed.1.A →+* B.ring) (marks₀ : B.Fibre → w.display.Ed.1.Mark)
    (P : B.chart.Pullback l.sectionAtZero)
    [Module.Free (Localization.Away P.d) (P.Cover B.ring)]
    [Module.Finite (Localization.Away P.d) (P.Cover B.ring)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover B.ring)]
    (u₀ : Sol P.zeroPoint (P.Cover B.ring))

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

set_option quotPrecheck false in
local notation "pass₀" =>
  A.p.comp (A.f.comp (O.g.comp (Desk.arrow (show O.D ≤ w.display.Ed.1 from w.display.le))))

set_option maxHeartbeats 400000 in
/-- A calibration on the given centre before instantiating the stage projections. -/
def CoveredFamily (tests : Set w.display.Ed.1.A) (q : ℕ) (room : ℝ) : Prop :=
    ∃ (cal : StageCalibration w) (g : w.display.Ed.1.E →+* k)
      (marks : Option cal.ι → w.display.Ed.1.Mark),
      cal.tests = tests ∧ cal.q = q ∧ cal.room = room ∧
      (∀ z, algebraMap k ℂ (g z) = z.val) ∧
      marks none = marks₀ (P.fibreEquiv B.ring u₀) ∧
      (∀ i, w.display.AtOrigin (P := P) (w.display.prepared.withOriginal cal.refs i)
        (marks i) cal.tests (cal.win i) δ w.x O.closed) ∧
      ∀ ψ : k →+* ℂ, ψ.comp g = algebraMap w.display.Ed.1.E ℂ → ∃ j,
        FibreAgreement w.display.Ed.1 (fun v : B.Fibre => v.toRingHom.comp δ)
          (fun z => A.E.total.exp (AbelianPanel.base A.H) (A.L ((pass₀).lift z)))
          (fun y => atMark A.E.total A.Z ((pass₀).lift y))
          (P.fibreEquiv B.ring u₀) ψ (marks (some j))

set_option maxHeartbeats 400000 in
include overK constK chartK chartL in
/-- All windows, the tests, the precision and the room belong to one band.
Every embedding fixing the desk has a matching mark on this very list. -/
theorem calibration_on_centre (original : w.OriginalAt) (chosen : A.A.Calibrated A.abVar)
    (facts : DeskFacts (B := B) w.display.Ed.1 (algebraMap k ℂ) w.x δ marks₀)
    (ne : Nonempty B.Fibre)
    (tests : Set w.display.Ed.1.A) (fin : tests.Finite) (q : ℕ) (room : ℝ) :
    CoveredFamily O w B δ marks₀ P u₀ tests q room := by
  obtain ⟨g, hg, J, finite, marks, orig, reg, torsion, hit⟩ :=
    marking_at O w.display.Ed.1 w.display.le B δ marks₀ w.x P u₀ facts
  letI : Finite J := finite
  have odd : Odd B.multiple :=
    Nat.coprime_two_right.mp (B.primeTo.of_dvd_right (dvd_mul_right 2 p))
  obtain ⟨refs, ready⟩ := LivePlan.GateAt.register_all.{0,0,0}
    (p := A.p) (g := A.f.comp O.g)
    (r := Desk.arrow (show O.D ≤ w.display.Ed.1 from w.display.le))
    (StageOrder.reserved_at_centre (a := a) (σ := algebraMap k ℂ) (B := B)
      w.display P δ w.x marks₀ w.gate facts ne) w.display.plan O.curve.good O.share Hom.Principal.id w.display.le
    A.A A.abVar A.universal chosen A.hL w.display.first w.display.second O.boundary
    w.display.prepared original marks reg odd torsion
  exact ⟨stageCalibration w refs marks ready tests fin q room, g, marks,
    rfl, rfl, rfl, hg, orig, stageCalibration_window w refs marks ready tests fin q room, hit⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
