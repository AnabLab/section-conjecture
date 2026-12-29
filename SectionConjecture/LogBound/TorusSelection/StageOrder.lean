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


variable {src : MarkedSource D (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

/-- The test for the selected display is fixed when choosing the two
centres. Both families of tables depend on that very test. -/
structure TestedDisplay (D : Type*) (X : D → Type*) (G : ∀ d, X d → Prop)
    (T : ∀ d, X d → Type*) where
  display : D
  x : X display
  gate : G display x
  table : T display x

/-- The gate at the marked display, followed by the actual slot and
composite descent. All later copies use this one display. -/
abbrev StageOrder (σ : k →+* ℂ) (ε : ℝ) (Bt : Ordinary.Tests Nd)
    (src : MarkedSource D (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (closed : src.Closed) (a : StageAt e)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) :=
  TestedDisplay (SectorDisplay Bt src a.d a.R₀)
    (fun d => d.Ed.1.A)
    (fun d => d.plan.Reserved (B := Bt) d.chart closed d.π d.onto)
    (fun d x => StageTables (e := e) (U := U) (K := K) (fun _ : Unit => d.s) σ ε n {x})

variable {closed : src.Closed} {a : StageAt e} {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

namespace StageOrder

/-- The two flag blocks have exactly the arity of the prefix register. -/
theorem dimension : (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim) = 2 * f.π.a := by rw [model_target_dim, two_mul]

end StageOrder

set_option maxHeartbeats 400000 in
/-- Choose the display at this order. The centre is selected after
reserving the test for both the original and the rebased paths. -/
theorem stage_order (offers : src.Offers Bt) (closed : src.Closed)
    (alg : ∀ w : Kd, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a₀ : U.At 0) (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) (hε : 0 < ε) (a : StageAt e) :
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
