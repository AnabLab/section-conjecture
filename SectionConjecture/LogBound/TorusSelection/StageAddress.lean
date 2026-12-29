import SectionConjecture.LogBound.TorusSelection.StageOrigin
import SectionConjecture.LogBound.TorusSelection.StagePlanOK
import SectionConjecture.LogBound.SeedEstimates.PlanFuels

/-! # The addresses and openings of the H display of the marked source -/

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


namespace StageOrder

open TraceCharts SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer CostedLists

variable (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n)
  {r : w.toPlan.input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ}
  (R : w.toPlan.systems.Realization r)
  [Fintype w.toPlan.input.Seed]
  [∀ t, Fintype (Routes.Vertex (w.toPlan.input.E t) (w.toPlan.input.A t)
    (w.toPlan.input.depth t))]
  [∀ t, DecidableEq (Routes.Vertex (w.toPlan.input.E t) (w.toPlan.input.A t)
    (w.toPlan.input.depth t))]
  [Nontrivial (r.P.Cover w.toPlan.B.ring)]
  {u : RegisterAt a} [NumberField f.π.F] [Algebra f.π.F ℂ]
  {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z} {st : SourceTerms}
  {tf : ScalarFormats} {cert : PriceCert v st tf}
  (ins : PriceInputs q cert)

/-- The address of a displayed code at this stage, with the sole
presentation of the marked source. -/
def address (c : w.display.s.plan.tree.Code) : w.toPlan.Λ := ⟨(), c⟩

set_option maxHeartbeats 400000 in
/-- Fix the composite and the hot vertex by a single code of the actual
tree. This predicate is the origin field of the registered issue pair. -/
def origin : HReading.PageOrigin (F := R.family) ins w.toPlan.cH :=
  StagePlan.originFor (D := w.toPlan) R ins w.address w.display.s.plan.fuelNode

end StageOrder
end
end SectionConjecture.LogBound.TorusSelection.Coverage
