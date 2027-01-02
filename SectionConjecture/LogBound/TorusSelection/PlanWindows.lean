import SectionConjecture.LogBound.TorusSelection.CalibrationAtOrigin

/-!
# The windows of the marked centre

Piece 14 of #5954, trmark 163–220. Keep the centre, its coordinate
map and the original marks as parameters until the last step. The
window at the original lift and the finitely many rebased windows then
come from one application of the calibration theorem.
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

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {K : Type} [Field K] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] {ε : ℝ}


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

section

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
/-- The four window requirements of `StageCalibration.Covers` before
specializing the centre, its desk map and its marks. In particular the
matching rebase uses the common exponential on the whole fibre. -/
def StageCalibration.WindowsAt (cal : StageCalibration w) : Prop :=
  ∃ (g : w.display.Ed.1.E →+* k) (marks : Option cal.ι → w.display.Ed.1.Mark),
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
/-- Keep all three tests when fixing the actual matching family. -/
private theorem windowsAt_of_covered (tests : Set w.display.Ed.1.A) (q : ℕ) (room : ℝ)
    (h : CoveredFamily O w B δ marks₀ P u₀ tests q room) :
    ∃ cal : StageCalibration w, cal.tests = tests ∧ cal.q = q ∧ cal.room = room ∧
      cal.WindowsAt O w B δ marks₀ P u₀ := by
  obtain ⟨cal, ground, mark, ht, hq, hr, hit⟩ := h
  exact ⟨cal, ht, hq, hr, ground, mark, hit⟩

/-- The matching windows at every lift of one marked centre. -/
def WindowsOnCentre (tests : Set w.display.Ed.1.A) (q : ℕ) (room : ℝ) : Prop :=
  ∀ (Q : B.chart.Pullback l.sectionAtZero)
    [Module.Free (Localization.Away Q.d) (Q.Cover B.ring)]
    [Module.Finite (Localization.Away Q.d) (Q.Cover B.ring)]
    [Algebra.Etale (Localization.Away Q.d) (Q.Cover B.ring)]
    (x : Sol Q.zeroPoint (Q.Cover B.ring)),
    ∃ cal : StageCalibration w, cal.tests = tests ∧ cal.q = q ∧ cal.room = room ∧
      cal.WindowsAt O w B δ marks₀ Q x

set_option maxHeartbeats 400000 in
private theorem windows_on_centre (tests : Set w.display.Ed.1.A) (q : ℕ) (room : ℝ)
    (h : OnMarkedCentre O w B δ marks₀ tests q room) :
    WindowsOnCentre O w B δ marks₀ tests q room := by
  intro Q _ _ _ x
  exact windowsAt_of_covered O w B δ marks₀ Q x tests q room (h Q x)

end

set_option maxHeartbeats 400000 in
private def windowDesk :=
  deskAtSlots (e := e) (ε := ε) (U := U) (n := n) (K := K)
    (σ := algebraMap k ℂ) (x := w.x) (fun _ : Unit => w.display.s) w.table

set_option maxHeartbeats 400000 in
/-- Use the desk and marks of the selected slots, as in `CalibratedOrder`. -/
def WindowsOnPlan (tests : Set w.display.Ed.1.A) (q : ℕ) (room : ℝ) : Prop :=
  (windowDesk O w).AtCentre (fun B δ m => WindowsOnCentre O w B δ m tests q room)

set_option maxHeartbeats 400000 in
include overK algK constK chartK chartL in
/-- The marked desk of the selected slots is the desk of this plan.
Use its original mark at the prescribed lift and retain all the windows
for the same tests, common exponent and room (trmark 163–186). -/
theorem stage_calibration_covers (original : w.OriginalAt)
    (chosen : A.A.Calibrated A.abVar)
    (tests : Set w.display.Ed.1.A) (fin : tests.Finite) (q : ℕ) (room : ℝ) :
    WindowsOnPlan O w tests q room := by
  refine (windowDesk O w).at_centre (fun B δ m => WindowsOnCentre O w B δ m tests q room) ?_
  intro K' B δ m facts ne
  apply windows_on_centre O w B δ m tests q room
  intro P _ _ _ u₀
  exact calibration_on_centre O w B δ m P u₀ original chosen facts ne tests fin q room

end
end SectionConjecture.LogBound.TorusSelection.Coverage
