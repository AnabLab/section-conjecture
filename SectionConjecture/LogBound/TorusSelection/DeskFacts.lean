import SectionConjecture.LogBound.TorusSelection.StagePlanOK

/-!
# Evaluation on the refined desk

The same descent keeps the gate test invertible and preserves the
evaluation at the common point. Each slot mark is over the ground field.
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
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

open SeedEstimates.GeneratingLine SeedEstimates.ArchSlice.Wire.ReferenceFeet
open SeedEstimates SeedEstimates.RootedSweep LegendreBlock MarkedCharts.HallFrames Transport
open Ordinary.Requests
open scoped Polynomial

variable {e : Setup l} {ε : ℝ} [Algebra K ℂ]
    {J : Type} [Finite J] (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)

variable {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

/-- The gate data read by the finite rebase construction on this desk. -/
def DeskFacts {L : IntermediateField K ℂ} {B : Centre U (2 * p) K L}
    (E : Desk Kd) (σ : k →+* ℂ) (x : E.A) (δ : E.A →+* B.ring)
    (m : B.Fibre → E.Mark) : Prop :=
  IsUnit (δ x) ∧ B.M.genericPoint.comp δ = (E : Hall).a.toRingHom ∧
  (∀ u, E.eval (m u) = σ.comp (u.toRingHom.comp δ)) ∧
  ∀ u : B.Fibre, JetChart.OverGround E (σ.comp (u.toRingHom.comp δ))

set_option maxHeartbeats 400000 in
omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] [Finite J] in
/-- Recover the evaluation on the joint centre from the tower comparison and slots. -/
theorem StageCentres.facts {x : Ed.1.A}
    (c : StageCentres (U := U) (K := K) (Ed := Ed) σ n {x})
    (incl : c.B₀.ring →+* c.B.ring)
    (point : c.B.M.genericPoint.comp incl = c.e₁.comp c.B₀.M.genericPoint)
    (hcmp : incl.comp c.δ₀ = c.δ) (slots : StageSlots s σ ε c.B c.δ) :
    DeskFacts (B := c.B) Ed.1 σ x c.δ slots.m := by
  refine ⟨c.units.down _ (Finset.mem_singleton_self _), ?_, slots.desk.down.1, ?_⟩
  · rw [← hcmp, ← RingHom.comp_assoc, point, RingHom.comp_assoc]
    exact c.point.down
  · intro u
    rw [← slots.desk.down.1 u]
    exact fun y => (Ed.1.loc (slots.m u)).commutes y

end
end SectionConjecture.LogBound.TorusSelection.Coverage
