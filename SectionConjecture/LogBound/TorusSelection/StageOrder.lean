import SectionConjecture.LogBound.TorusSelection.StageTables
import SectionConjecture.LogBound.TorusSelection.GatePrefix
import SectionConjecture.LogBound.SeedBridge.SectorGate

/-!
# Actual stage plans on the marked desk

Trperiod 52–54, trmark 45–62, 95–119 and 155–220. Take the one
prepared presentation at the stage degree and order. Name its gate
before both centres, keep that test invertible, and price the towers
of this same plan. The horizontal and the H indices are both the
single presentation, independently of the numbers of shots or labels.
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

/-- The gate at the marked display, followed by the actual slot and
composite descent. All later copies use this one display. -/
structure StageOrder (σ : k →+* ℂ) (ε : ℝ) (Bt : Ordinary.Tests Nd)
    (src : MarkedSource D h₀) (closed : src.Closed) (a : StageAt e) (n : Fin h₀) where
  display : SectorDisplay Bt src a.d a.R₀
  x : display.Ed.1.A
  gate : display.plan.Reserved (B := Bt) display.chart closed display.π display.onto x
  table : StageTables (e := e) (U := U) (K := K)
    (fun _ : Unit => display.s) σ ε n {x}

variable {closed : src.Closed} {a : StageAt e} {n : Fin h₀}

namespace StageOrder

variable (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n)

/-- The actual desk test is a unit on the centre chosen with the tours. -/
theorem unit_test : IsUnit (w.table.δ w.x) :=
  w.table.units.down _ (Finset.mem_singleton_self _)

/-- The two flag blocks have exactly the arity of the prefix register. -/
theorem dimension : h₀ = 2 * f.π.a := by rw [model_target_dim, two_mul]

/-- The generic evaluation of the first desk survives the comparison
of the actual towers with the common centre. -/
theorem desk_point : w.table.B.M.genericPoint.comp w.table.δ =
    (w.display.Ed.1 : Hall).a.toRingHom := by
  rw [← w.table.hcmp.down, ← RingHom.comp_assoc, w.table.cmp.point, RingHom.comp_assoc]
  exact w.table.point.down

/-- The chosen marking of every point over the centre supplies the
ground-field condition, independently of the eventual embedding. -/
theorem over_ground (u : w.table.B.Fibre) :
    JetChart.OverGround w.display.Ed.1 (σ.comp (u.toRingHom.comp w.table.δ)) := by
  rw [← w.table.desk.down.1 u]
  exact fun x => (w.display.Ed.1.loc (w.table.m u)).commutes x

open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

set_option maxHeartbeats 400000 in
/-- Apply the reserved test directly to the final cover on this centre.
The desk evaluation is the one of the slot spread. -/
theorem gate_at (P : w.table.B.chart.Pullback l.sectionAtZero)
    [Module.Free (Localization.Away P.d) (P.Cover w.table.B.ring)]
    [Module.Finite (Localization.Away P.d) (P.Cover w.table.B.ring)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover w.table.B.ring)] :
    LivePlan.GateAt.{0,0} (P := P) (B := Bt) w.display.s
      ((tilt (jetSum (R := a.R₀) w.display.P w.display.V) a.R₀).pull
        (Desk.arrow (show D ≤ w.display.Ed.1 from w.display.le)))
      w.display.chart closed w.display.π w.display.onto w.table.δ w.x := by
  letI : Finite w.table.B.Fibre := CentreFibre.finite w.table.B.chart.centre w.table.B.ring
  obtain ⟨u⟩ := w.table.fibre.down
  exact w.gate.2.2 P w.table.δ w.unit_test ⟨u, σ, w.over_ground u⟩

end StageOrder

set_option maxHeartbeats 400000 in
/-- Choose the display at this order. The centre is selected after
reserving the test for both the original and the rebased paths. -/
theorem stage_order (offers : src.Offers Bt) (closed : src.Closed)
    (alg : ∀ w : Kd, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a₀ : U.At 0) (n : Fin h₀) (hε : 0 < ε) (a : StageAt e) :
    Nonempty (StageOrder (U := U) (K := K) σ ε Bt src closed a n) := by
  obtain ⟨d⟩ := offers.at_order a.d a.R₀
  obtain ⟨x, gate⟩ := d.reserve closed
  have test : ∀ y ∈ ({x} : Finset d.Ed.1.A), y ≠ 0 := by
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact gate.1
  obtain ⟨t⟩ := stage_tables (e := e) (fun _ : Unit => d.s) alg he a₀ n {x} test hε
  exact ⟨⟨d, x, gate, t⟩⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
