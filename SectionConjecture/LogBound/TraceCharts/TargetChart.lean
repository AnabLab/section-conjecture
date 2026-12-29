import SectionConjecture.LogBound.Extension.Geometric
import SectionConjecture.LogBound.InverseChart.ParameterChange

/-!
# The ground chart on the projected target

Trperiod 981–1013. Use the actual target of the fixed projection.
The two presentations of the pullback use the same scheme. Compare
the identity points by projection before transporting the chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Projection.Geometry

open SAV AV Counterexample.Coordinates CategoryTheory AlgebraicGeometry Limits
open scoped MonObj

attribute [local instance] pullbackGrpObj

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)

local instance : Algebra P.F k := P.incl.toAlgebra

/-- The geometric target and the base change of the ground variety
put the identity at the same scheme point. -/
theorem target_origin :
    (Additive.toMul (0 : (target P).Point k)).left =
      (Additive.toMul (0 : (P.A.baseChange k).Point k)).left := by
  let incl : spec P.F k ⟶ (Over.map (ground P)).obj (spec k k) :=
    Over.homMk (𝟙 _) (by
      rw [Category.id_comp]
      exact spec_map_comp_eq (RingHom.ext fun _ => rfl))
  have h : ((Over.mapPullbackAdj (ground P)).homEquiv (spec k k) P.A.sch).symm
      (1 : spec k k ⟶ (target P).sch) = 1 :=
    ((yonedaGrpObjIsoOfRepresentableBy _ _ (pullbackRepresentableBy (ground P) P.A.sch)).hom.app
      (Opposite.op (spec k k))).hom.map_one
  have h₀ := congrArg (fun f => (incl ≫ f).left) h
  rw [Over.comp_left, pullback_homEquiv_symm_left] at h₀
  apply pullback.hom_ext
  · change (1 : spec k k ⟶ (target P).sch).left ≫ pullback.fst _ _ =
      (Additive.toMul (0 : (P.A.baseChange k).Point k)).left ≫
        pullback.fst P.A.sch.hom (baseMap P.F k)
    rw [← (toBaseChange (k := k) P.A).map_zero, toBaseChange_fst]
    simp only [incl, Over.homMk_left, Category.id_comp, MonObj.comp_one] at h₀
    exact h₀
  · exact (Over.w _).trans (Over.w _).symm

private abbrev transport {A B : AbVar k} (j : A.sch ⟶ B.sch) [IsOpenImmersion j.left]
    (h : (Additive.toMul (0 : A.Point k)).left ≫ j.left =
      (Additive.toMul (0 : B.Point k)).left) (C : OriginChart A) : OriginChart B where
  R := C.R
  inclusion := C.inclusion ≫ j
  isOpen := by rw [Over.comp_left]; infer_instance
  origin := C.origin
  point_origin := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change (specMap C.origin ≫ C.inclusion ≫ j).left = _
    rw [← Category.assoc, Over.comp_left, ← h]
    exact congrArg (fun z : A.Point k => (Additive.toMul z).left ≫ j.left) C.point_origin

/-- The base change of a ground origin chart, as a chart on the
target of the fixed arithmetic projection. -/
abbrev targetChart (O : OriginChart P.A) : OriginChart (target P) :=
  let j : (P.A.baseChange k).sch ⟶ (target P).sch :=
    Over.homMk (𝟙 (P.A.baseChange k).sch.left) (Category.id_comp _)
  letI : IsOpenImmersion j.left := inferInstanceAs
    (IsOpenImmersion (𝟙 (P.A.baseChange k).sch.left))
  transport j ((Category.comp_id _).trans (target_origin P).symm) (O.baseChange (k := k))

end SectionConjecture.LogBound.Projection.Geometry
