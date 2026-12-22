import SectionConjecture.AbelianVarieties.Subvariety.ProductDimension
import OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricFieldComponents

/-!
# Abelian variety attached to a connected closed subgroup

Geometric infrastructure for the fixed projections in Proposition 11.1
(`prop:kummer2`). The reduced model, smoothness and integrality are
already proved in `Subvariety/Model`, `Smooth` and `ProductDimension`.
-/

open SAV CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {A B G : AbVar k}

namespace Subvariety

omit [Field k] in
/-- A scheme smooth over a field is reduced: its stalks are regular local
rings, hence domains. -/
private lemma isReduced_of_smooth {K : Type} [Field K] {X : Scheme} (f : X ⟶ Spec (.of K))
    [Smooth f] : IsReduced X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f x
    infer_instance
  exact isReduced_of_isReduced_stalk X

variable [IsAlgClosed k] (H : Subvariety G)

/-- Proposition 11.1 (`prop:kummer2`), abelian subvarieties.
Lift the unit, product and inverse by `lift_of_points` and use
`OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts.groupOfMono`
and `groupOfMono_isMonHom`. The specialization `GeneratedClosed`
in that dependency only covers the complex base. -/
theorem group_exists : ∃ α : GrpObj H.model, letI := α; IsMonHom H.inclusion := by
  have : Smooth (H.model ⊗ H.model).hom := by
    rw [Over.tensorObj_hom]
    exact MorphismProperty.comp_mem @Smooth _ _
      (inferInstanceAs (Smooth (Limits.pullback.fst H.model.hom H.model.hom)))
      (inferInstanceAs (Smooth H.model.hom))
  have : IsReduced (H.model ⊗ H.model).left := isReduced_of_smooth (H.model ⊗ H.model).hom
  have : IsReduced (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (IsReduced (Spec (.of k)))
  have : LocallyOfFiniteType (𝟙_ (Over (Spec (.of k)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))
  obtain ⟨e, he⟩ := H.lift_of_points (X := 𝟙_ _) η[G.sch] fun p => by
    have h : p ≫ η[G.sch] = (1 : spec k k ⟶ G.sch) := by
      rw [Hom.one_def]
      congr 1
      exact toUnit_unique _ _
    exact (congrArg (fun z => (Additive.ofMul z : G.Point k) ∈ H.points) h).mpr
      H.points.zero_mem
  obtain ⟨m, hm⟩ := H.lift_of_points
    ((fst H.model H.model ≫ H.inclusion) * (snd H.model H.model ≫ H.inclusion)) fun p => by
      rw [MonObj.comp_mul]
      exact H.points.add_mem (H.in_points p _) (H.in_points p _)
  obtain ⟨v, hv⟩ := H.lift_of_points H.inclusion⁻¹ fun p => by
    rw [GrpObj.comp_inv]
    have h := H.points.neg_mem (H.in_points p (𝟙 _))
    rwa [Category.id_comp] at h
  exact ⟨OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts.groupOfMono H.inclusion e m v
    he hm hv, OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts.groupOfMono_isMonHom
    H.inclusion e m v he hm hv⟩

/-- Proposition 11.1 (`prop:kummer2`), geometric integrality over
the algebraically closed base. Use `model_integral`, `model_smooth`
and `GeometricFieldComponents.Construction.integral_geometricallyIrreducible_over_algClosed`. -/
theorem model_geometricallyIntegral : GeometricallyIntegral H.model.hom := by
  have h₁ : GeometricallyReduced H.model.hom := by
    constructor
    intro K _ y Z fst snd h
    have : Smooth snd := MorphismProperty.of_isPullback h inferInstance
    exact isReduced_of_smooth snd
  have h₂ : GeometricallyIrreducible H.model.hom := by
    open OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricFieldComponents.Construction in
    exact integral_geometricallyIrreducible_over_algClosed H.model.hom
  exact GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible.ge _ _ _ ⟨h₁, h₂⟩

/-- The chosen reduced abelian variety with its subgroup law. -/
def variety : AbVar k where
  sch := H.model
  group := H.group_exists.choose
  integral := H.model_geometricallyIntegral

def varietyInclusion : H.variety.sch ⟶ G.sch := H.inclusion

instance inclusion_mon : IsMonHom H.varietyInclusion :=
  (H.group_exists).choose_spec

def embed : H.variety.Point K →+ G.Point K where
  toFun x := Additive.ofMul (Additive.toMul x ≫ H.varietyInclusion)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp H.varietyInclusion)
  map_add' x y := congrArg Additive.ofMul
    (MonObj.mul_comp (Additive.toMul x) (Additive.toMul y) H.varietyInclusion)

theorem embed_injective : Function.Injective (H.embed (K := K)) := by
  intro x y he
  apply Additive.toMul.injective
  exact (cancel_mono H.inclusion).mp (congrArg Additive.toMul he)

theorem range_embed (x : G.Point K) : (∃ y, H.embed y = x) ↔ image x ∈ H.carrier := by
  constructor
  · rintro ⟨y, rfl⟩
    exact H.inclusion_mem _
  · intro hx
    have : AlgebraicGeometry.IsReduced (spec k K).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of K)))
    obtain ⟨g, hg⟩ := H.lift_of_range (Additive.toMul x) (by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum K) z default]
      exact hx)
    exact ⟨Additive.ofMul g, congrArg Additive.ofMul hg⟩

end Subvariety
end
end SectionConjecture.AV
