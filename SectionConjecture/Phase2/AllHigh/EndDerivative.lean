import SectionConjecture.Phase2.HighProjection.EndRing
import SectionConjecture.Phase2.HighProjection.Differential
import SectionConjecture.AbelianVarieties.Cyclic
import SectionConjecture.AbelianVarieties.AtlasLine

/-!
# Translating the differential of an endomorphism

For §3, `lem:ax-product` (`03-tangent.tex`, lines 218–222), compare the differential on
the smooth locus of a subvariety and its image with the action on the ambient Lie algebra.
-/

set_option autoImplicit false

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection
variable {A : AbVar ℂ}

/-- The translation used in the definition of the tangent space subtracts `x` on points. -/
theorem point_comp_shift (x y : A.Point ℂ) :
    Additive.toMul y ≫ shift x = Additive.toMul (y - x) := by
  rw [shift, GrpObj.comp_div, ← Category.assoc, comp_base, Category.id_comp, Category.comp_id]
  rfl

/-- Translating the source by `x` amounts to translating the target by its image. -/
theorem shift_act (f : endRing A) (x : A.Point ℂ) :
    (shift x).left ≫ act (rep f) = act (rep f) ≫ (shift (hom f x)).left := by
  let φ := (rep f).choose
  have hh (y : A.Point ℂ) : Additive.toMul (hom f y) = Additive.toMul y ≫ φ :=
    (rep f).choose_spec y
  have he : shift x ≫ φ = φ ≫ shift (hom f x) := by
    have : IsReduced A.sch.left := isReduced_sch A
    apply OAI.AlgebraicGeometry.Albanese.Construction.ClosedPoints.hom_ext_of_points
    intro p
    let q : spec ℂ ℂ ⟶ A.sch := Over.homMk p.left ((Over.w p).trans (spec_self ℂ).symm)
    have h : q ≫ shift x ≫ φ = q ≫ φ ≫ shift (hom f x) := by
      let y : A.Point ℂ := Additive.ofMul q
      change Additive.toMul y ≫ shift x ≫ φ = Additive.toMul y ≫ φ ≫ shift (hom f x)
      rw [← Category.assoc, point_comp_shift, ← hh, map_sub, ← Category.assoc, ← hh, point_comp_shift]
    have hh₀ : p.left ≫ (shift x ≫ φ).left = p.left ≫ (φ ≫ shift (hom f x)).left :=
      congrArg Over.Hom.left h
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left]
    exact hh₀
  exact congrArg Over.Hom.left he

/-- The scheme point of the image is computed by the same morphism as `lieEnd`. -/
theorem act_schemePt (f : endRing A) (x : A.Point ℂ) :
    (act (rep f)).pt (schemePt x) = schemePt (hom f x) :=
  Scheme.pt.ext (congrArg Over.Hom.left ((rep f).choose_spec x).symm)

/-- Suppose the diagram of an endomorphism on a subvariety and its image is smooth at `a`.
The induced map of translated tangent spaces then maps onto the entire target space. -/
theorem tangent_le_map_of_smooth {X Y : Scheme.{0}} {i : X ⟶ A.sch.left}
    {j : Y ⟶ A.sch.left} (f : endRing A) (x : A.Point ℂ)
    {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ} {ψ : X ⟶ Y} {a : X.pt ℂ}
    (hψ : ψ ≫ j = i ≫ act (rep f)) (hπ : ψ ≫ ρ = π) (hs : ψ.SmoothAt a.support)
    {T U : Submodule ℂ (LieC A)} (e : π.Tangent a ≃ₗ[ℂ] T)
    (e' : ρ.Tangent (ψ.pt a) ≃ₗ[ℂ] U)
    (he : ∀ v s, (e v).val.raw s = v.raw ((i ≫ (shift x).left).rawMap s))
    (he' : ∀ v s, (e' v).val.raw s = v.raw ((j ≫ (shift (hom f x)).left).rawMap s)) :
    U ≤ T.map (lieEnd f) := by
  intro u hu
  obtain ⟨w, hw⟩ := e'.surjective ⟨u, hu⟩
  obtain ⟨v, rfl⟩ := Scheme.Hom.SmoothAt.surjective_relD hπ rfl hs w
  refine ⟨e v, (e v).property, ?_⟩
  refine Eq.trans ?_ (congrArg Subtype.val hw)
  apply Scheme.Hom.Tangent.ext_raw
  intro s
  rw [lieEnd, lieMap_raw (rep f) (rep f).choose_spec, he, he', Scheme.Hom.relD_raw]
  change v.raw ((i ≫ (shift x).left).rawMap ((act (rep f)).rawMap s)) = _
  rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, ← RingHom.comp_apply,
    ← Scheme.Hom.comp_rawMap, Category.assoc, shift_act, ← Category.assoc ψ, hψ, Category.assoc]

end SectionConjecture.Phase2.AllHigh
