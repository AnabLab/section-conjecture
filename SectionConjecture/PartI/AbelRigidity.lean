import Mathlib.LinearAlgebra.Countable
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.BaseChange
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Foundations.Jacobian
import SectionConjecture.Standard.EndomorphismRing
import SectionConjecture.PartI.CountableAbel
import SectionConjecture.PartI.GenericAbel

/-!
# Rigidity of the difference of two Abel values

Over the complex numbers, endomorphisms of a fixed abelian variety form
a finitely generated group. The universal property of the Albanese map
therefore bounds the number of differences of values at two fixed points.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry SAV CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- The endomorphisms of an abelian variety over an algebraically closed field of
characteristic zero form a countable type. -/
theorem countable_abelianVariety_endomorphisms {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k] (J : AbelianVariety k) : Countable (J ⟶ J) := by
  obtain ⟨U, hU, hmem⟩ := Standard.IntegralEnd.exists_finite_span J.toOver
  have : Module.Finite ℤ U := Module.Finite.of_fg hU
  have : Countable U := Finsupp.Countable.of_moduleFinite (R := ℤ)
  let e (f : J ⟶ J) : U :=
    ⟨Additive.ofMul (AbelianVariety.Hom.toOverHom f), hmem _ inferInstance⟩
  have he : Function.Injective e := fun _ _ h ↦
    AbelianVariety.Hom.toOverHom_injective (congrArg (fun u : U ↦ u.val.toMul) h)
  exact he.countable

/-- For two fixed rational points, the differences of their values under maps into their
Albanese variety form a countable set. This uses the factorization of the translated
map through the Albanese morphism at the second point. -/
theorem countable_differences_of_albanese {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {X : Over (Spec (.of k))} {J : AbelianVariety k}
    (p q : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (a : X ⟶ J.toOver) (ha : AbelianVariety.IsAlbanese q a) :
    (Set.range fun f : X ⟶ J.toOver ↦ (p ≫ f) / (q ≫ f)).Countable := by
  have : Countable (J ⟶ J) := countable_abelianVariety_endomorphisms J
  refine (Set.countable_range (fun ψ : J ⟶ J ↦ p ≫ a ≫ AbelianVariety.Hom.toOverHom ψ)).mono ?_
  rintro _ ⟨f, rfl⟩
  let f₀ : X ⟶ J.toOver := f / (toUnit X ≫ q ≫ f)
  have hq : q ≫ f₀ = η[J.toOver] := by
    change q ≫ (f / (toUnit X ≫ q ≫ f)) = _
    rw [GrpObj.comp_div, ← Category.assoc q, comp_toUnit, toUnit_unit, Category.id_comp,
      div_self']
    rfl
  obtain ⟨ψ, hψ, _⟩ := ha.existsUnique_fac J f₀ hq
  refine ⟨ψ, ?_⟩
  change p ≫ a ≫ AbelianVariety.Hom.toOverHom ψ = (p ≫ f) / (q ≫ f)
  rw [hψ]
  change p ≫ (f / (toUnit X ≫ q ≫ f)) = _
  rw [GrpObj.comp_div, ← Category.assoc p, comp_toUnit, toUnit_unit, Category.id_comp]

/-- At fixed points of a base-changed curve, all differences of values of maps to its
base-changed Jacobian lie in a countable set. This is the countability input for
descent of Abel differences in draft Lemma 9.3 (`lem:fibre`). -/
theorem JacobianData.countable_baseChange_differences {K L : Type} [Field K] [Field L]
    [Algebra K L] [CharZero L] [IsAlgClosed L] {X : SmoothProjCurve K}
    (jd : JacobianData K X) (p q : X.Point L) :
    (Set.range fun f : X.baseChange L ⟶ (jd.J.baseChange L).toOver ↦
      (p ≫ f) / (q ≫ f)).Countable :=
  countable_differences_of_albanese p q (jd.abelJacobi L q) (jd.isAlbanese L q)

/-- The differences of values at two fixed geometric points remain countable after
projection to the original variety. -/
theorem JacobianData.countable_abelValue_differences {K L : Type} [Field K] [Field L]
    [Algebra K L] [CharZero L] [IsAlgClosed L] {X : SmoothProjCurve K}
    (jd : JacobianData K X) (p q : spec K L ⟶ X.toOver) :
    (Set.range fun f : X.baseChange L ⟶ (jd.J.baseChange L).toOver ↦
      abelValue (ofTC jd.J) f (AlgHom.id K L) p -
        abelValue (ofTC jd.J) f (AlgHom.id K L) q).Countable := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let T := 𝟙_ (Over (Spec (.of L)))
  let e : (T ⟶ (jd.J.baseChange L).toOver) ≃*
      ((Over.map s).obj T ⟶ jd.J.toOver) :=
    TauCeti.GroupScheme.baseChangePointMulEquiv s (Grp.mk jd.J.toOver) T
  let i : spec K L ⟶ (Over.map s).obj T := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ (𝟙 _ ≫ s) = s
    simp)
  let project (x : T ⟶ (jd.J.baseChange L).toOver) : (ofTC jd.J).Point L :=
    Additive.ofMul (i ≫ e x)
  have he (f : X.baseChange L ⟶ (jd.J.baseChange L).toOver) (y : spec K L ⟶ X.toOver) :
      project (X.rationalPointOfSpec y ≫ f) = abelValue (ofTC jd.J) f (AlgHom.id K L) y := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change i.left ≫ (e (X.rationalPointOfSpec y ≫ f)).left =
      (baseChangeValue f (AlgHom.id K L) y).left
    rw [show i.left = 𝟙 _ from rfl, Category.id_comp]
    change ((X.rationalPointOfSpec y).left ≫ f.left) ≫
      pullback.fst jd.J.toOver.hom s = baseChangePoint (AlgHom.id K L) y ≫ f.left ≫
        pullback.fst jd.J.toOver.hom s
    calc
      _ = (X.rationalPointOfSpec y).left ≫ f.left ≫ pullback.fst jd.J.toOver.hom s :=
        Category.assoc _ _ _
      _ = _ := congrArg (fun z ↦ z ≫ f.left ≫ pullback.fst jd.J.toOver.hom s)
        (X.rationalPointOfSpec_left y)
  have hdiv (x y : T ⟶ (jd.J.baseChange L).toOver) :
      project (x / y) = project x - project y := by
    apply Additive.toMul.injective
    change i ≫ e (x / y) = (i ≫ e x) / (i ≫ e y)
    rw [map_div, GrpObj.comp_div]
  refine ((jd.countable_baseChange_differences (X.rationalPointOfSpec p)
    (X.rationalPointOfSpec q)).image project).mono ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨(X.rationalPointOfSpec p ≫ f) / (X.rationalPointOfSpec q ≫ f), ⟨f, rfl⟩, ?_⟩
  rw [hdiv, he, he]

end SectionConjecture

open AlgebraicGeometry CategoryTheory SAV

namespace SectionConjecture

/-- Rigidity for the Abel maps in §6 (`sec:solv`). A morphism over the function field
takes two constant points to points whose difference is constant. Over the complex
numbers all such differences come from one Albanese map by endomorphisms. Hence
there are only countably many possible values as the embedding varies. -/
theorem JacobianData.abelValue_sub_constant {K F E : Type} [Field K] [NumberField K]
    [Field E] [Algebra K E] [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    {X : SmoothProjCurve K} (jd : JacobianData K X)
    (φ : X.baseChange E ⟶ (baseChangeOver K E).obj (ofTC jd.J).sch) (i : E →ₐ[K] Ω F)
    (p q : spec K (Kbar K F) ⟶ X.toOver) :
    ∃ t : (ofTC jd.J).Point (Kbar K F),
      abelValue (ofTC jd.J) φ i (specMap (Kbar K F).val ≫ p) -
        abelValue (ofTC jd.J) φ i (specMap (Kbar K F).val ≫ q) =
          (ofTC jd.J).map (Kbar K F).val t := by
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Algebra K ℂ := j.toRingHom.toAlgebra
  let k : Kbar K F →ₐ[K] ℂ := IsAlgClosed.lift
  let : Algebra (Kbar K F) ℂ := k.toAlgebra
  have : IsScalarTower K (Kbar K F) ℂ := .of_algebraMap_eq fun t ↦ (k.commutes t).symm
  apply exists_constant_of_countable_realizations hF
  refine (jd.countable_abelValue_differences (specMap k ≫ p) (specMap k ≫ q)).mono ?_
  rintro _ ⟨e, rfl⟩
  let u := e.restrictScalars K
  have he : u.comp (Kbar K F).val = k := AlgHom.ext fun x ↦ e.commutes x
  have hmap (z : spec K (Kbar K F) ⟶ X.toOver) :
      abelValue (ofTC jd.J) (baseChangeMorphism φ (u.comp i)) (AlgHom.id K ℂ) (specMap k ≫ z) =
        (ofTC jd.J).map u (abelValue (ofTC jd.J) φ i (specMap (Kbar K F).val ≫ z)) := by
    refine (abelValue_baseChangeMorphism (ofTC jd.J) φ (u.comp i)
      (AlgHom.id K ℂ) (specMap k ≫ z)).trans ?_
    refine Eq.trans ?_ (map_abelValue (ofTC jd.J) φ i (u.comp i) u rfl
      (specMap (Kbar K F).val ≫ z)).symm
    rw [← Category.assoc, ← specMap_comp, he]
    rfl
  refine ⟨baseChangeMorphism φ (u.comp i), ?_⟩
  exact (congrArg₂ (· - ·) (hmap p) (hmap q)).trans
    (map_sub ((ofTC jd.J).map u) _ _).symm

end SectionConjecture
