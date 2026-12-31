import SectionConjecture.LogBound.SeedEstimates.OriginalOpen
import SectionConjecture.LogBound.SeedBridge.MarkedOrigin
import SectionConjecture.LogBound.TorusSelection.StagePlanOK

/-!
# A stage order retaining its original reference

In trmark 163–186 the initial display and all changes of reference
use a single desk open. Choose the additional tests for the initial
display before either of the two centres.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open FlagInterpolation GeometricDetection SeedEstimates.CircleSeed.GeometricTree Ordinary SeedCategory
open CategoryTheory Matrix MvPolynomial AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel

variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} (U : ScalarOpen V.family)
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]


variable [Tangent.Current] {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

local notation "h₀" => n + AGp.dim (model Gav)

variable {U}

/-- The first column of the relative period is unchanged by the two pullbacks. -/
theorem MarkedOrigin.fixed {X : SectorInputs U hh hinj} (O : MarkedOrigin X) :
    ∀ v j, (O.source.relative.P v).val j (.inl ()) = if j = .inl () then 1 else 0 := by
  intro v j
  change (X.A.F.P.P (X.p.lift ((X.f.comp O.g).lift v))).val j (.inl ()) = _
  rw [X.A.row]
  rcases j with ⟨⟩ | j <;> simp

end SectionConjecture.LogBound.SeedBridge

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

/-- The selected plan itself has the jet equation and the three rank tests. -/
def StageOrder.OriginalAt (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n) : Prop :=
  w.display.prepared.cols.OriginalAt w.display.chart w.x

/-- Keep this extra datum when eliminating the stage plan into the rule. -/
def OriginalPlanOK (src : MarkedSource D (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (closed : src.Closed)
    (plan : StagePlan σ ε (d := initialDesk D) (Bt := Bt) (U := U) (K := K) a n) : Prop :=
  ∃ w : StageOrder (U := U) (K := K) σ ε Bt src closed a n, w.toPlan = plan ∧ w.OriginalAt

set_option maxHeartbeats 400000 in
/-- Choose the original tests before the joint ledger. -/
theorem original_plan_ok (offers : src.Offers Bt) (closed : src.Closed)
    (fixed : ∀ v j, (src.relative.P v).val j (.inl ()) = if j = .inl () then 1 else 0)
    (alg : ∀ w : Kd, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a₀ : U.At 0) (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) (hε : 0 < ε) (a : StageAt e) :
    ∃ plan : StagePlan σ ε (d := initialDesk D) (Bt := Bt) (U := U) (K := K) a n,
      OriginalPlanOK src closed plan := by
  letI : HodgeMetric.Rules := HodgeMetric.rules
  obtain ⟨d⟩ := offers.at_order a.d a.R₀
  obtain ⟨u, gate⟩ := d.reserve closed
  obtain ⟨y, hy, reg⟩ := d.prepared.cols.original_open (B := Bt) d.chart
    (tilt_period_jetCut (R := a.R₀) (W := d.V) d.first
      (Desk.arrow (show D ≤ d.Ed.1 from d.le)) fixed) u
  have h := gate.mul hy
  have test : ∀ z ∈ ({u * y} : Finset d.Ed.1.A), z ≠ 0 := by
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact h.1
  obtain ⟨t⟩ := stage_tables (e := e) (fun _ : Unit => d.s) alg he a₀ n {u * y} test hε
  let w : StageOrder (U := U) (K := K) σ ε Bt src closed a n := ⟨d, u * y, h, t⟩
  exact ⟨w.toPlan, w, rfl, reg⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
