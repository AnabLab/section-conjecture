import SectionConjecture.PartI.AbelFactor

/-!
# Division points of Abel differences

Translation cancels in a difference, so a pointed factorization suffices for arbitrary morphisms.
This supports the Abel tests in Lemma 9.3 (`lem:fibre`).
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory SAV
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- Translating a morphism to take the chosen point to the origin does not affect
differences of its values. These differences factor through the original Jacobian,
compatibly with coefficient maps over the field of definition. -/
theorem JacobianData.exists_abelDifference_factor
    {K E L : Type} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    {X : SmoothProjCurve K} (jd : JacobianData K X) (ξ : spec K E ⟶ X.toOver)
    (A : SAV.AbVar E) (ψ : X.baseChange E ⟶ A.sch) :
    ∃ h : (ofTC jd.J).Point L →+ A.Point L,
      (∀ y y' : spec K L ⟶ X.toOver,
        h (abelValue (ofTC jd.J) (jd.genericAbel ξ) (IsScalarTower.toAlgHom K E L) y -
          abelValue (ofTC jd.J) (jd.genericAbel ξ) (IsScalarTower.toAlgHom K E L) y') =
          relativeAbelValue A ψ y - relativeAbelValue A ψ y') ∧
      ∀ (f : L →ₐ[E] L) x, h ((ofTC jd.J).map (f.restrictScalars K) x) = A.map f (h x) := by
  let p := X.rationalPointOfSpec ξ
  let ψ' := ψ / (toUnit (X.baseChange E) ≫ p ≫ ψ)
  have hp : p ≫ ψ' = MonObj.one (X := A.sch) := by
    change p ≫ (ψ / (toUnit (X.baseChange E) ≫ p ≫ ψ)) = _
    rw [GrpObj.comp_div, ← Category.assoc p, comp_toUnit, toUnit_unit, Category.id_comp,
      div_self']
    rfl
  obtain ⟨h, hy, hf⟩ := jd.exists_abelValue_factor (L := L) ξ A ψ' hp
  let c : A.Point L := Additive.ofMul (toUnit (spec E L) ≫ p ≫ ψ)
  have hval (y : spec K L ⟶ X.toOver) : relativeAbelValue A ψ' y = relativeAbelValue A ψ y - c := by
    apply Additive.toMul.injective
    change pointOfScalarTower y ≫ (ψ / (toUnit (X.baseChange E) ≫ p ≫ ψ)) =
      (pointOfScalarTower y ≫ ψ) / (toUnit (spec E L) ≫ p ≫ ψ)
    rw [GrpObj.comp_div, ← Category.assoc (pointOfScalarTower y), comp_toUnit]
  refine ⟨h, fun y y' ↦ ?_, hf⟩
  rw [map_sub, hy y, hy y', hval y, hval y']
  abel

/-- A fixed division point of the generic Abel difference maps to a fixed division
point of the relative morphism, even if the relative morphism is not pointed. -/
theorem JacobianData.exists_fixed_abelDifference_division
    {K F : Type} [Field K] [Field F] [Algebra K F]
    (E : IntermediateField F (Ω F)) [IsScalarTower K E (Ω F)]
    {X : SmoothProjCurve K} (jd : JacobianData K X) (ξ : spec K E ⟶ X.toOver)
    (q : spec K (Kbar K F) ⟶ X.toOver) (A : SAV.AbVar E) (ψ : X.baseChange E ⟶ A.sch)
    (n : ℕ) (b : (ofTC jd.J).Point (Ω F))
    (hb : n • b = genericAbelDifference X (ofTC jd.J) (jd.genericAbel ξ)
      (IsScalarTower.toAlgHom K E (Ω F)) ξ q)
    (σ : Gal(Ω F / F))
    (hσ : σ ∈ (E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F))).fixingSubgroup)
    (hσb : (ofTC jd.J).map (σ.toAlgHom.restrictScalars K) b = b) :
    ∃ (f : Gal(Ω F / E)) (b' : A.Point (Ω F)), (∀ x, f x = σ x) ∧
      n • b' = relativeAbelValue A ψ (specMap (IsScalarTower.toAlgHom K E (Ω F)) ≫ ξ) -
        relativeAbelValue A ψ (specMap (Kbar K F).val ≫ q) ∧
      A.map f.toAlgHom b' = b' := by
  have hE : E ≤ E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F)) := le_sup_left
  let f : Gal(Ω F / E) :=
    { σ.toRingEquiv with
      commutes' := fun x ↦
        (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ x (hE x.property) }
  have hf : f.toAlgHom.restrictScalars K = σ.toAlgHom.restrictScalars K := AlgHom.ext fun _ ↦ rfl
  obtain ⟨h, hy, he⟩ := jd.exists_abelDifference_factor (L := Ω F) ξ A ψ
  refine ⟨f, h b, fun _ ↦ rfl, ?_, ?_⟩
  · rw [← map_nsmul, hb]
    exact hy (specMap (IsScalarTower.toAlgHom K E (Ω F)) ≫ ξ) (specMap (Kbar K F).val ≫ q)
  · rw [← he, hf, hσb]

end SectionConjecture
