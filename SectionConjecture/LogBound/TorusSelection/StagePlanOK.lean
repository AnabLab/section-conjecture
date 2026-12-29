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

set_option quotPrecheck false in
local notation "h₀" => f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim

variable {src : MarkedSource D h₀}


open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open Ordinary.Requests

attribute [local instance] Clarity.holds
open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

variable {closed : src.Closed} {a : StageAt e} {n : Fin h₀}

private abbrev codeSize {m : FI} (_ : GradePresentation m) : FI := m

set_option maxHeartbeats 400000 in
/-- Forget the preparation witnesses but keep the same slot and composite
displays, desk evaluation, flags, degree, order and horizontal columns. -/
def StageOrder.toPlan (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n) :
    StagePlan σ ε (d := initialDesk D) (Bt := Bt) (U := U) (K := K) a n where
  Ed := w.display.Ed
  J := Unit
  finJ := inferInstance
  s := fun _ => w.display.s
  K₁ := w.table.K₁
  fieldK₁ := w.table.fieldK₁
  algK₁ := w.table.algK₁
  finK₁ := w.table.finK₁
  B₀ := w.table.B₀
  δ₀ := w.table.δ₀
  e₁ := w.table.e₁
  hz := w.table.hz
  L := w.table.L
  algL := w.table.algL
  towerL := w.table.towerL
  B := w.table.B
  δ := w.table.δ
  fibre := w.table.fibre
  unit := w.table.unit
  M := w.table.M
  plans := w.table.plans
  fee := w.table.fee
  shadow := w.table.shadow
  sections := w.table.sections
  cmp := w.table.cmp
  hcmp := w.table.hcmp
  S := w.table.S
  occ := w.table.occ
  carr := w.table.carr
  m := w.table.m
  marked := w.table.marked
  central := w.table.central
  desk := w.table.desk
  depth := w.table.depth
  boxes := w.table.boxes
  Λ := DisplayCode (fun _ : Unit => w.display.s)
  finΛ := inferInstance
  O := fun j => ((displayAssembly (fun _ : Unit => w.display.s) j).atArcs
    (Ordinary.requests.{0,0} w.display.s.plan w.display.s.allowed j.2).template).O
  I := fun j => (codeSize ((displayAssembly (fun _ : Unit => w.display.s) j).atArcs
    (Ordinary.requests.{0,0} w.display.s.plan w.display.s.allowed j.2).template)).α
  fintypeI := fun _ => inferInstance
  decI := fun _ => inferInstance
  V := displayTensor (fun _ : Unit => w.display.s)
  N₀ := fun _ => w.table.M
  det₀ := fun j => (w.table.plans j).det
  D₀ := atDisplay w.table.plans w.table.cmp
  G₀ := w.table.G₀
  T := w.table.T
  matched := w.table.matched
  jH := ()
  h := h₀
  Fl := shiftedFlag src.T a.d a.R₀
  Yp := (tilt (jetSum (R := a.R₀) w.display.P w.display.V) a.R₀).pull
    (Desk.arrow (show D ≤ w.display.Ed.1 from w.display.le))
  pl := w.display.plan
  cH := w.display.prepared.cols
  ι := Unit
  finι := inferInstance
  dh := fun _ => h₀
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
def StagePlanOK (src : MarkedSource D h₀) (closed : src.Closed)
    (plan : StagePlan σ ε (d := initialDesk D) (Bt := Bt) (U := U) (K := K) a n) : Prop :=
  ∃ w : StageOrder (U := U) (K := K) σ ε Bt src closed a n, w.toPlan = plan

/-- Specialize the source only after the order is given. -/
theorem stage_plan_ok (offers : src.Offers Bt) (closed : src.Closed)
    (alg : ∀ w : Kd, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a₀ : U.At 0) (n : Fin h₀) (hε : 0 < ε) (a : StageAt e) :
    ∃ plan : StagePlan σ ε (d := initialDesk D) (Bt := Bt) (U := U) (K := K) a n,
      StagePlanOK src closed plan := by
  obtain ⟨w⟩ := stage_order offers closed alg he a₀ n hε a
  exact ⟨w.toPlan, w, rfl⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
