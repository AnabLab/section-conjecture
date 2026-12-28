import SectionConjecture.LogBound.TraceCharts.PointOver
import SectionConjecture.LogBound.TraceCharts.TargetEvaluation

/-!
# Addition on the transported complex points

Trperiod 981–1013. On the geometric target the projection to the
ground variety respects addition, so transport of the displaced
point agrees with addition on the pair chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Projection Projection.Geometry Vertical AV Counterexample.Coordinates
open scoped MonObj

attribute [local instance] pullbackGrpObj

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p) [Algebra P.F ℂ] [Algebra k ℂ]
  (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)

/-- Transport the sum of the ordinary point and its perturbation. -/
theorem target_pointOver_add (x y : (model P.A).pt (base P.F ℂ)) :
    pointOver hincl (targetCart P) (x + y) =
      pointOver hincl (targetCart P) x + pointOver hincl (targetCart P) y := by
  let i : spec P.F ℂ ⟶ (Over.map (ground P)).obj (spec k ℂ) :=
    Over.homMk (𝟙 _) (by
      rw [Category.id_comp]
      exact spec_map_comp_eq hincl)
  let d (a : (target P).Point ℂ) :=
    i ≫ ((Over.mapPullbackAdj (ground P)).homEquiv _ _).symm (Additive.toMul a)
  have hd (a : (target P).Point ℂ) :
      (d a).left = (Additive.toMul a).left ≫ (targetCart P).hom := by
    change (i ≫ _).left = _
    rw [Over.comp_left, pullback_homEquiv_symm_left]
    exact Category.id_comp _
  have hadd (a b : (target P).Point ℂ) : d (a + b) = d a * d b := by
    change i ≫ ((Over.mapPullbackAdj (ground P)).homEquiv _ _).symm
      (Additive.toMul a * Additive.toMul b) = _
    rw [pullbackGrpObj_mul, MonObj.comp_mul]
  have h (z : P.A.Point ℂ) :
      d (pointOver hincl (targetCart P) (points P.A ℂ z)) = Additive.toMul z := by
    apply Over.OverMorphism.ext
    rw [hd]
    exact (projection_iff_pointOver hincl (targetCart P) _ _).mpr rfl
  obtain ⟨x, rfl⟩ := (points P.A ℂ).surjective x
  obtain ⟨y, rfl⟩ := (points P.A ℂ).surjective y
  rw [← map_add, eq_comm, ← projection_iff_pointOver, ← hd, hadd, h, h]
  rfl

end SectionConjecture.LogBound.TraceCharts
