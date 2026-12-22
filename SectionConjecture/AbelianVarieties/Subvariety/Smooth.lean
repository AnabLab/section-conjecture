import SectionConjecture.AbelianVarieties.Subvariety.Model

/-!
# Transitivity and smoothness

A single involution through each pair of rational points witnesses
transitivity of the reduced closed subgroup. This is sufficient for
smoothness by the transitivity criterion of OAI's Albanese construction.
-/

open SAV CategoryTheory AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open OAI.AlgebraicGeometry.Stratification.Basic
open OAI.AlgebraicGeometry.Albanese.Construction
open scoped MonObj

namespace SectionConjecture.AV.Subvariety

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} (A : Subvariety G)

variable [IsAlgClosed k]

/-- Transitivity by restriction of x ↦ p + q − x. -/
theorem transitive (p q : 𝟙_ (Over (Spec (.of k))) ⟶ A.model) :
    ∃ e : A.model ≅ A.model, p ≫ e.hom = q := by
  let c := (p ≫ A.inclusion) * (q ≫ A.inclusion)
  let f := (toUnit A.model ≫ c) / A.inclusion
  have hf (x : spec k k ⟶ A.model) :
      (Additive.ofMul (x ≫ f) : G.Point k) ∈ A.points := by
    rw [show f = _ from rfl, GrpObj.comp_div, ← Category.assoc,
      show c = _ from rfl, MonObj.comp_mul]
    exact A.points.sub_mem
      (A.points.add_mem (A.in_points (x ≫ toUnit A.model) p)
        (A.in_points (x ≫ toUnit A.model) q)) (A.inclusion_mem _)
  obtain ⟨t, ht⟩ := A.lift_of_points f hf
  have hi : t ≫ t = 𝟙 _ := by
    apply (cancel_mono A.inclusion).mp
    rw [Category.assoc, ht, Category.id_comp]
    unfold f
    rw [GrpObj.comp_div, comp_toUnit_assoc, ht]
    unfold f
    exact div_div_cancel _ _
  refine ⟨⟨t, t, hi, hi⟩, ?_⟩
  change p ≫ t = _
  apply (cancel_mono A.inclusion).mp
  rw [Category.assoc, ht]
  unfold f c
  rw [GrpObj.comp_div, comp_toUnit_assoc, toUnit_unit, Category.id_comp, mul_div_cancel_left]

instance model_smooth : Smooth A.model.hom :=
  ReducedFactor.smooth_of_point_transitive A.model A.transitive

end
end SectionConjecture.AV.Subvariety
