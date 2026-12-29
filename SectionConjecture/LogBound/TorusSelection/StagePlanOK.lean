import SectionConjecture.LogBound.TorusSelection.StageOrder
import SectionConjecture.LogBound.TorusSelection.StagePlan

/-!
# The plan of the actual marked stage

The plan in the rule must be the forgetful image of the marked display
chosen at this degree and order. The same display supplies both the
horizontal factor and the H diagram. The gate register is chosen from
the actual cold windows on the resulting graph.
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

attribute [local instance] Clarity.holds
open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

variable {closed : src.Closed} {a : StageAt e} {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

set_option maxHeartbeats 400000 in
/-- Forget the preparation witnesses but keep the same slot and composite
displays, desk evaluation, flags, degree, order and horizontal columns. -/
def StageOrder.toPlan (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n) :
    StagePlan σ ε (d := initialDesk D) (Bt := Bt) (U := U) (K := K) a n where
  Ed := w.display.Ed
  J := Unit
  finJ := inferInstance
  s := fun _ => w.display.s
  ts := {w.x}
  table := w.table
  jH := ()
  h := (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)
  Fl := shiftedFlag src.T a.d a.R₀
  Yp := (tilt (jetSum (R := a.R₀) w.display.P w.display.V) a.R₀).pull
    (Desk.arrow (show D ≤ w.display.Ed.1 from w.display.le))
  pl := w.display.plan
  cH := w.display.prepared.cols
  ι := Unit
  finι := inferInstance
  dh := fun _ => (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)
  dd := fun _ => a.d
  dr := fun _ => a.R₀
  ds := id
  dZ := fun _ => (tilt (jetSum (R := a.R₀) w.display.P w.display.V) a.R₀).pull
    (Desk.arrow (show D ≤ w.display.Ed.1 from w.display.le))
  dF := fun _ => shiftedFlag src.T a.d a.R₀
  dplan := fun _ => w.display.plan
  cols := fun _ => w.display.prepared.cols

/-- The rule may eliminate this equality to recover the original gate,
the initial and cold exhibits, every reference chart, the single
vertex map and the unchanged ledger at all windows. -/
def StagePlanOK (src : MarkedSource D (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) (closed : src.Closed)
    (plan : StagePlan σ ε (d := initialDesk D) (Bt := Bt) (U := U) (K := K) a n) : Prop :=
  ∃ w : StageOrder (U := U) (K := K) σ ε Bt src closed a n, w.toPlan = plan

/-- Specialize the source only after the order is given. -/
theorem stage_plan_ok (offers : src.Offers Bt) (closed : src.Closed)
    (alg : ∀ w : Kd, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a₀ : U.At 0) (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) (hε : 0 < ε) (a : StageAt e) :
    ∃ plan : StagePlan σ ε (d := initialDesk D) (Bt := Bt) (U := U) (K := K) a n,
      StagePlanOK src closed plan := by
  obtain ⟨w⟩ := stage_order offers closed alg he a₀ n hε a
  exact ⟨w.toPlan, w, rfl⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
