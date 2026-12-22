import SectionConjecture.AbelianVarieties.Subvariety.ProductDimension
import OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricFieldComponents

/-!
# Abelian variety attached to a connected closed subgroup

Geometric infrastructure for the fixed projections in Proposition 11.1
(`prop:kummer2`). The reduced model, smoothness and integrality are
already proved in `Subvariety/Model`, `Smooth` and `ProductDimension`.
-/

open SAV CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {A B G : AbVar k}

namespace Subvariety

variable [IsAlgClosed k] (H : Subvariety G)

/-- Proposition 11.1 (`prop:kummer2`), abelian subvarieties.
Lift the unit, product and inverse by `lift_of_points` and use
`OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts.groupOfMono`
and `groupOfMono_isMonHom`. The specialization `GeneratedClosed`
in that dependency only covers the complex base. -/
theorem group_exists : ∃ α : GrpObj H.model, letI := α; IsMonHom H.inclusion := by
  sorry

/-- Proposition 11.1 (`prop:kummer2`), geometric integrality over
the algebraically closed base. Use `model_integral`, `model_smooth`
and `GeometricFieldComponents.Construction.integral_geometricallyIrreducible_over_algClosed`. -/
theorem model_geometricallyIntegral : GeometricallyIntegral H.model.hom := by
  sorry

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
