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

variable {K' : IntermediateField K ℂ} (B : Centre U (2 * p) K K')
    (δ : w.display.Ed.1.A →+* B.ring) (marks₀ : B.Fibre → w.display.Ed.1.Mark)

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

/-- The calibration uses the stated tests, common exponent and room for each
choice of a joint cover and its original lift. -/
def OnMarkedCentre (tests : Set w.display.Ed.1.A) (q : ℕ) (room : ℝ) : Prop :=
  ∀ (P : B.chart.Pullback l.sectionAtZero)
    [Module.Free (Localization.Away P.d) (P.Cover B.ring)]
    [Module.Finite (Localization.Away P.d) (P.Cover B.ring)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover B.ring)]
    (u₀ : Sol P.zeroPoint (P.Cover B.ring)),
    CoveredFamily O w B δ marks₀ P u₀ tests q room

private def atSlots {C : Type*} {T : C → ℕ → Type*} {Bound : ℕ → Prop}
    {Shadow Sections : ∀ c m, T c m → Prop} {Comparison : ∀ c m, T c m → Type*}
    {Agrees : ∀ c m t, Comparison c m t → Prop}
    {Slots : C → Type*} {F : ∀ c m t, Comparison c m t → DisplayFamily}
    (a : descentTables C T Bound Shadow Sections Comparison Agrees Slots F)
    (P : ∀ c, Slots c → Prop) : Prop := P a.towers.centres a.slots

omit [Tangent.Current] in
private theorem from_slots {C : Type*} {T : C → ℕ → Type*} {Bound : ℕ → Prop}
    {Shadow Sections : ∀ c m, T c m → Prop} {Comparison : ∀ c m, T c m → Type*}
    {Agrees : ∀ c m t, Comparison c m t → Prop}
    {Slots : C → Type*} {F : ∀ c m t, Comparison c m t → DisplayFamily}
    (a : descentTables C T Bound Shadow Sections Comparison Agrees Slots F)
    (P : ∀ c, Slots c → Prop)
    (keep : ∀ c m t (cmp : Comparison c m t), Agrees c m t cmp → ∀ slots, P c slots) :
    atSlots a P :=
  keep _ _ _ a.towers.cmp a.towers.hcmp.down a.slots

set_option maxHeartbeats 400000 in
/-- Specialize to the very centre, desk and marks of the plan. -/
def CalibratedOrder (tests : Set w.display.Ed.1.A) (q : ℕ) (room : ℝ) : Prop :=
  atSlots w.table (fun c slots => OnMarkedCentre O w c.B c.δ slots.m tests q room)

set_option maxHeartbeats 400000 in
include overK algK constK chartK chartL in
/-- The selected order admits one family including all the rebases at the prescribed lift. -/
theorem calibration_at_origin (original : w.OriginalAt) (chosen : A.A.Calibrated A.abVar)
    (tests : Set w.display.Ed.1.A) (fin : tests.Finite) (q : ℕ) (room : ℝ) :
    CalibratedOrder O w tests q room :=
  from_slots w.table (fun c slots => OnMarkedCentre O w c.B c.δ slots.m tests q room)
    (fun c _ _ cmp hcmp slots => by
      intro P _ _ _ u₀
      exact calibration_on_centre O w c.B c.δ slots.m P u₀ original chosen
        (StageCentres.facts (fun _ : Unit => w.display.s) c cmp.incl cmp.point hcmp slots)
        c.fibre.down tests fin q room)

end
end SectionConjecture.LogBound.TorusSelection.Coverage
