import SectionConjecture.LogBound.TorusSelection.ScheduleFinite
import SectionConjecture.LogBound.SeedEstimates.ReferenceDepth
import SectionConjecture.LogBound.TorusSelection.StageCalibration

/-!
# Schedule and precision at one calibration

Trmark 188–211 and 345–346. Fix the precision for the whole finite
family of marked origins, including the original chart. Use this
same choice in the menu, its scalar floor and its probe order.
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

variable {closed : src.Closed} {a : StageAt e} {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}


namespace StageCalibration

open OAI.NumberTheory.Transcendence.Groups Matrix

variable {w : StageOrder (U := U) (K := K) σ ε Bt src closed a n}
    (cal : StageCalibration w)

/-- The joint loss is fixed before a level or an embedding is requested. -/
def loss : ℕ :=
  (w.display.prepared.cols.a.references_depth
    (fun i => (w.display.prepared.withOriginal cal.refs i).prepared)).choose

local notation "red" => fun n : ℕ => GeneralLinearGroup.map (PadicInt.toZModPow (p := 2) n)

set_option maxHeartbeats 400000 in
/-- Use the original arithmetic input for all the reference bases.
Only the endpoints of the two routes have to agree. -/
theorem compare (i : Option cal.ι) (len j : ℕ) (hj : len + cal.loss ≤ j)
    (v y : w.display.Ed.1.Mark)
    (p₁ p₂ : w.display.Ed.1.Route (w.display.Ed.1.loc v) (w.display.Ed.1.loc y))
    (he : red j (w.display.prepared.cols.a.input v y p₁) =
      red j (w.display.prepared.cols.a.input v y p₂)) :
    let b := (w.display.prepared.withOriginal cal.refs i).prepared.cols
    red len (b.a.markedMatrix b.b v y p₁) = red len (b.a.markedMatrix b.b v y p₂) :=
  (w.display.prepared.cols.a.references_depth
    (fun i => (w.display.prepared.withOriginal cal.refs i).prepared)).choose_spec i len j hj v y p₁ p₂ he

/-- Reserve the entire schedule at the selected stage, before forming
a menu or obtaining a price certificate. -/
def stageSchedule (T : ScheduleTemplates) : ScheduleBounds :=
  (stage_schedule T cal.loss (PriceChange.RoleSlots.Orders.bandCharge a.r.window.toBand)).choose

/-- The band and the dyadic reference loss are those of this calibration. -/
theorem stageSchedule_ok (T : ScheduleTemplates) :
    ScheduleOK T cal.loss (PriceChange.RoleSlots.Orders.bandCharge a.r.window.toBand)
      (cal.stageSchedule T) :=
  (stage_schedule T cal.loss (PriceChange.RoleSlots.Orders.bandCharge a.r.window.toBand)).choose_spec

end StageCalibration

end
end SectionConjecture.LogBound.TorusSelection.Coverage
