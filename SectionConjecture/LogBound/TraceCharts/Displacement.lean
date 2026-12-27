import SectionConjecture.LogBound.TraceCharts.NearChart
import SectionConjecture.LogBound.TraceCharts.Perturbation
import SectionConjecture.LogBound.TraceCharts.PointOver
import SectionConjecture.LogBound.TraceCharts.TargetEvaluation

/-!
# The physical displacement in the ground chart

Trperiod 981–1013. The same inverse as in the angular average
places the perturbation on the right chart. Each ordinary parameter
reads the corresponding component of the original displacement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.Perturbation

open SAV AV CategoryTheory AlgebraicGeometry Limits Filter Topology
open OAI.NumberTheory.Transcendence Vertical Trace TraceRows
open Projection.Geometry Counterexample.Coordinates

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ] [Algebra k ℂ]
  (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)

include hincl in
/-- The identity of the actual geometric target lies above the
identity of the fixed ground model, also as a complex point. -/
theorem pointOver_zero : pointOver hincl (targetCart P) 0 = 0 := by
  let : Algebra P.F k := P.incl.toAlgebra
  have : IsScalarTower P.F k ℂ := .of_algebraMap_eq' hincl.symm
  rw [← map_zero (points P.A ℂ)]
  symm
  apply (projection_iff_pointOver hincl (targetCart P) _ _).mp
  have h := toBaseChange_fst (k := k) P.A (0 : P.A.Point ℂ)
  rw [map_zero] at h
  refine Eq.trans ?_ h
  have he : (Additive.toMul (0 : (target P).Point ℂ)).left =
      (Additive.toMul (0 : (P.A.baseChange k).Point ℂ)).left := by
    let f := Algebra.ofId k ℂ
    rw [← ((target P).map f).map_zero, ← ((P.A.baseChange k).map f).map_zero]
    exact congrArg (fun t => (specMap f).left ≫ t) (target_origin P)
  rw [he]
  rfl

variable (D : Perturbation P)

/-- The chart reading of the physical displacement. -/
def displacement (δ : Space P.a) : D.W.R →+* ℂ :=
  chartValue D.W (pointOver hincl (targetCart P) (D.q.ξ δ))

/-- At the centre this is the original augmentation. -/
theorem displacement_zero :
    D.displacement hincl 0 = (Algebra.ofId k ℂ).toRingHom.comp D.W.origin.toRingHom := by
  rw [displacement, D.q.ξ_zero, pointOver_zero, ← D.W.point_atZero, chartValue_point]
  rfl

/-- The displacement lies in the chart and has the required
coordinates on a single neighbourhood for every function. -/
theorem displacement_spec :
    ∀ᶠ δ in 𝓝 (0 : Space P.a),
      (∀ i, D.displacement hincl δ (D.params i) = δ i) ∧
      (∀ x, AnalyticAt ℂ (fun z => D.displacement hincl z x) δ) ∧
      ∃ x : D.W.R →ₐ[k] ℂ, D.W.point x = pointOver hincl (targetCart P) (D.q.ξ δ) ∧
        x.toRingHom = D.displacement hincl δ := by
  let : Algebra P.F k := P.incl.toAlgebra
  have : IsScalarTower P.F k ℂ := .of_algebraMap_eq' hincl.symm
  filter_upwards [eventually_pointAt_κ hincl (targetCart P) D.q D.W (target_zero_support P),
    eventually_analyticAt_chartValue_κ hincl (targetCart P) D.q D.W (target_zero_support P),
    D.q.coords_ξ] with δ hδ ha hc
  obtain ⟨x, hx⟩ := (D.W.exists_point_iff _).mpr hδ
  change D.W.point x = pointOver hincl (targetCart P) (D.q.ξ δ) at hx
  have he : x.toRingHom = D.displacement hincl δ := by
    rw [displacement, ← hx, chartValue_point]
  refine ⟨?_, ha, x, hx, he⟩
  obtain ⟨y, hy, h⟩ := D.coordinates x
  have eq := (projection_iff_pointOver hincl (targetCart P) _ _).mp hy
  have h₁ : points P.A ℂ (D.O.point y) = D.q.ξ δ :=
    ((AGp.cartAlong (model P.A) (targetCart P)).pt (base_over hincl)).symm.injective
      ((points (target P) ℂ).symm.injective (eq.symm.trans hx))
  rw [h₁, hc] at h
  intro i
  rw [← he]
  exact congrFun h.symm i

end SectionConjecture.LogBound.TraceCharts.Perturbation
