import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.AlgebraicGeometry.AbelianScheme.HomExtension

/-!
# Uniqueness of good models over a discrete valuation ring (#557, item A7)

Over a discrete valuation ring, two good models of an abelian variety are isomorphic as group
schemes, compatibly with their generic fibres. This is the Néron extension property for
abelian schemes, which openai/math proves
(`OAI.AlgebraicGeometry.AbelianScheme.HomExtension.neron_extension_of_abelian_hom`).
Consequently the `p`-rank of the reduction does not depend on the model
(`GoodModel.pRank_eq`), and `A.reductionPRank O p` is the `p`-rank of any good model
(`GoodModel.reductionPRank_eq`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.AbelianScheme.HomExtension

namespace SectionConjecture

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k}

section DVR

variable [IsDiscreteValuationRing O]

/-- A homomorphism of generic fibres of two good models extends uniquely to the models. -/
theorem _root_.SAV.AbVar.GoodModel.existsUnique_extension (𝒜 ℬ : A.GoodModel O)
    (φ : (genericFibre O).obj 𝒜.sch ⟶ (genericFibre O).obj ℬ.sch) [IsMonHom φ] :
    ∃! f : 𝒜.sch ⟶ ℬ.sch, IsMonHom f ∧ (genericFibre O).map f = φ :=
  neron_extension_of_abelian_hom (R := O) (K := k) 𝒜.sch ℬ.sch φ inferInstance

/-- **Good models over a DVR are unique**: two good models are isomorphic as group schemes,
compatibly with the identifications of their generic fibres with `A`. -/
theorem _root_.SAV.AbVar.GoodModel.exists_iso (𝒜 ℬ : A.GoodModel O) :
    ∃ e : 𝒜.sch ≅ ℬ.sch, IsMonHom e.hom ∧
      (genericFibre O).map e.hom = 𝒜.generic.hom ≫ ℬ.generic.inv := by
  obtain ⟨f, ⟨hf, hfg⟩, -⟩ := 𝒜.existsUnique_extension ℬ (𝒜.generic.hom ≫ ℬ.generic.inv)
  obtain ⟨g, ⟨hg, hgg⟩, -⟩ := ℬ.existsUnique_extension 𝒜 (ℬ.generic.hom ≫ 𝒜.generic.inv)
  have hfg' : f ≫ g = 𝟙 _ := by
    obtain ⟨u, -, hu⟩ := 𝒜.existsUnique_extension 𝒜 (𝟙 _)
    refine (hu _ ⟨inferInstance, ?_⟩).trans (hu _ ⟨inferInstance, ?_⟩).symm
    · rw [Functor.map_comp, hfg, hgg]
      simp
    · simp
  have hgf' : g ≫ f = 𝟙 _ := by
    obtain ⟨u, -, hu⟩ := ℬ.existsUnique_extension ℬ (𝟙 _)
    refine (hu _ ⟨inferInstance, ?_⟩).trans (hu _ ⟨inferInstance, ?_⟩).symm
    · rw [Functor.map_comp, hfg, hgg]
      simp
    · simp
  exact ⟨⟨f, g, hfg', hgf'⟩, hf, hfg⟩

end DVR

section Iso

variable {𝒜 ℬ : A.GoodModel O}

/-- An isomorphism of models that respects the group laws identifies their points. -/
def _root_.SAV.AbVar.GoodModel.pointEquivOfIso (e : 𝒜.sch ≅ ℬ.sch) [IsMonHom e.hom]
    {S : Type} [CommRing S] (f : O →+* S) : 𝒜.PointOf f ≃+ ℬ.PointOf f where
  toFun x := Additive.ofMul (Additive.toMul x ≫ e.hom)
  invFun y := Additive.ofMul (Additive.toMul y ≫ e.inv)
  left_inv x := by simp; rfl
  right_inv y := by simp; rfl
  map_add' x y := MonObj.mul_comp (Additive.toMul x) (Additive.toMul y) e.hom

/-- An isomorphism of models that respects the group laws preserves the `p`-rank. -/
theorem _root_.SAV.AbVar.GoodModel.pRank_eq_of_iso (e : 𝒜.sch ≅ ℬ.sch) [IsMonHom e.hom]
    (p : ℕ) [Fact p.Prime] : 𝒜.pRank p = ℬ.pRank p := by
  let u := SAV.AbVar.GoodModel.pointEquivOfIso e (specialGeometric O)
  let E : TateModule p (𝒜.PointOf (specialGeometric O)) ≃ₗ[ℤ_[p]]
      TateModule p (ℬ.PointOf (specialGeometric O)) :=
    LinearEquiv.ofLinearMap (TateModule.mapLinearMap u.toAddMonoidHom)
      (TateModule.mapLinearMap u.symm.toAddMonoidHom)
      (by
        ext x n
        simp [TateModule.mapLinearMap_apply, TateModule.proj_map])
      (by
        ext x n
        simp [TateModule.mapLinearMap_apply, TateModule.proj_map])
  exact E.finrank_eq

end Iso

variable [IsDiscreteValuationRing O]

/-- **The `p`-rank does not depend on the good model** over a DVR. -/
theorem _root_.SAV.AbVar.GoodModel.pRank_eq (𝒜 ℬ : A.GoodModel O) (p : ℕ) [Fact p.Prime] :
    𝒜.pRank p = ℬ.pRank p := by
  obtain ⟨e, he, -⟩ := 𝒜.exists_iso ℬ
  exact SAV.AbVar.GoodModel.pRank_eq_of_iso e p

/-- Over a DVR, `A.reductionPRank O p` is the `p`-rank of any good model. -/
theorem _root_.SAV.AbVar.GoodModel.reductionPRank_eq (𝒜 : A.GoodModel O) (p : ℕ)
    [Fact p.Prime] : A.reductionPRank O p = 𝒜.pRank p := by
  unfold SAV.AbVar.reductionPRank
  split_ifs with h
  · exact SAV.AbVar.GoodModel.pRank_eq _ _ p
  · exact absurd ⟨𝒜⟩ h

end SectionConjecture
