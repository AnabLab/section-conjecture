import SectionConjecture.LogBound.TorusSelection.DisplayTowers
import SectionConjecture.LogBound.SeedEstimates.TowerShadow

/-!
# Shadowed towers of the displayed equations

Trmark 95–119 and 155–220. Select one ordered presentation of every
code before the common descent. The comparison for the actual list
is the restriction of that descent to those prescribed origins.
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

open SeedEstimates.GeneratingLine

open Ordinary.Requests
open scoped Polynomial

variable {K₁ : Type} [Field K₁] [Algebra K K₁]
    {J : Type} [Finite J]
    (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (B₀ : Centre U (2 * p) K (⊤ : IntermediateField K K₁))
    (δ : Ed.1.A →+* B₀.ring) (e : K₁ →+* ℂ)
    (hz : ∀ x : k, (e.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x)
set_option maxHeartbeats 400000 in
/-- Retain the systems of loops at the desk selected by the common
generic point. The list is finite before any extra origins are chosen.
Use `display_towers_for` with the origins of these very plans. -/
theorem display_shadow_plans
    (hd : (e.comp B₀.M.genericPoint).comp δ = (Ed.1 : Hall).a.toRingHom) :
    ∃ (M : ℕ) (plans : ∀ j, DisplayTower s B₀ δ e hz M j),
      (∀ j, (displayAssembly s j).fee ≤ M) ∧ ∀ j, (plans j).Shadowed := by
  classical
  obtain ⟨M, cost⟩ := (Set.finite_range (fun j => (displayAssembly s j).fee)).bddAbove
  have fee (j) : (displayAssembly s j).fee ≤ M := cost ⟨j, rfl⟩
  have hd₀ : (Ed.1 : Hall).eval (Ed.1 : Hall).zero = (e.comp B₀.M.genericPoint).comp δ := by
    rw [hd]
    exact congrArg (fun x => Sol.toRingHom x) (Ed.1 : Hall).loc_zero
  have := B₀.M.domain
  have pick (j : DisplayCode s) : ∃ t : DisplayTower s B₀ δ e hz M j, t.Shadowed := by
    let q := Ordinary.requests.{0,0} (s j.1).plan (s j.1).allowed j.2
    obtain ⟨v⟩ := (displayAssembly s j).chart q.template
    obtain ⟨t, _, ht⟩ := (displayAssembly s j).tower_shadow σ hz δ v (fee j)
      B₀.spreadChart_etale
      (RingHom.Etale.of_bijective (f := RingHom.id B₀.ring[X]) Function.bijective_id)
      (RingHom.comp_id _) _ hd₀
    exact ⟨t, ht⟩
  exact ⟨M, fun j => (pick j).choose, fee, fun j => (pick j).choose_spec⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
