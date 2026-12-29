import SectionConjecture.LogBound.TorusSelection.DeskFacts

/-!
# Apply the reserved gate at the selected order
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

namespace StageOrder

variable (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n)

open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

attribute [local instance] Clarity.holds

set_option maxHeartbeats 400000 in
/-- The coordinate and centre of the selected plan are the ones
retained by the table on the reserved singleton. -/
theorem deskFacts :
    TableDesk (e := e) (U := U) (K := K) (σ := σ) (ε := ε)
      (n := n) (x := w.x) (fun _ : Unit => w.display.s) w.table :=
  facts_of_tables (e := e) (U := U) (K := K) (σ := σ) (ε := ε)
    (n := n) (x := w.x) (fun _ : Unit => w.display.s) w.table

section
variable (d : SectorDisplay Bt src a.d a.R₀)
    {L : IntermediateField K ℂ} {B : Centre U (2 * p) K L}
    (P : B.chart.Pullback l.sectionAtZero)
    [Module.Free (Localization.Away P.d) (P.Cover B.ring)]
    [Module.Finite (Localization.Away P.d) (P.Cover B.ring)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover B.ring)]

/-- The gate conditions on the original display, evaluated on a joint cover. -/
def DisplayGate (closed : src.Closed) (δ : d.Ed.1.A →+* B.ring) (x : d.Ed.1.A) : Prop :=
  LivePlan.GateAt.{0,0} (P := P) (B := Bt) d.s
    ((tilt (jetSum (R := a.R₀) d.P d.V) a.R₀).pull
      (Desk.arrow (show D ≤ d.Ed.1 from d.le)))
    d.chart closed d.π d.onto δ x

set_option maxHeartbeats 400000 in
omit [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] in
/-- Apply the reserved gate to the chosen centre. -/
theorem reserved_at_centre (δ : d.Ed.1.A →+* B.ring)
    (x : d.Ed.1.A) (marks : B.Fibre → d.Ed.1.Mark)
    (gate : d.plan.Reserved (B := Bt) d.chart closed d.π d.onto x)
    (facts : DeskFacts (B := B) d.Ed.1 σ x δ marks)
    (ne : Nonempty B.Fibre) : DisplayGate (a := a) (B := B) d P closed δ x := by
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  obtain ⟨u⟩ := ne
  exact gate.2.2 P δ facts.1 ⟨u, σ, facts.2.2.2 u⟩
end

end StageOrder
end
end SectionConjecture.LogBound.TorusSelection.Coverage
