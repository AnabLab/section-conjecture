import SectionConjecture.PartI.SplitLocalStatements
import SectionConjecture.PartI.SplitField.Image

/-! # Transport of the projector and its image (draft §4, equation `smallE`) -/

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pointwise TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture.SplitPieces

open LocalCover SplitLocal AbelianVariety

variable {Ω : Type} [Field Ω]

private theorem end_congr_eq {A B : AbelianVariety Ω} (i : A ≅ B)
    (x : AbelianVariety.End A) (y : AbelianVariety.End B) :
    AbelianVariety.End.congr i x = y ↔
      AbelianVariety.End.toHom x ≫ i.hom = i.hom ≫ AbelianVariety.End.toHom y := by
  rw [← AbelianVariety.End.toHom_inj, AbelianVariety.End.toHom_congr, Iso.inv_comp_eq]

variable {k K : Type} [Field k] [Field K] [Algebra k Ω] [Algebra K Ω]
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {X' : SmoothProjCurve K} {𝒥' : X'.AbelJacobiSystem} {z' : X'.Point K}
  {O' : ValuationSubring K} {𝒢' : GoodModels 𝒥' z' O'}
  {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O}
  {hV' : V.comap (algebraMap K Ω) = O'} {p : ℕ} [Fact p.Prime] {b n : ℕ}

/-- An identification of the Tate modules carrying `L'` to `L` and `W'` to `W` and
intertwining deck actions also intertwines the projector numerators. -/
theorem projectorNum_of_deckTate
    (q : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : q.curve.AbelJacobiSystem)
    (q' : ZQuotient 𝒥' z' 𝒢' Ω hV' p b n) (𝒥Z' : q'.curve.AbelJacobiSystem)
    {W : Submodule ℤ_[p] (tate 𝒥 Ω p)} {W' : Submodule ℤ_[p] (tate 𝒥' Ω p)}
    (e : tate 𝒥' Ω p ≃ₗ[ℤ_[p]] tate 𝒥 Ω p)
    (hL : (connected 𝒥' z' 𝒢' hV' p).map e.toLinearMap = connected 𝒥 z 𝒢 hV p)
    (hW : W'.map e.toLinearMap = W)
    (i : 𝒥Z'.J.baseChange Ω ≅ 𝒥Z.J.baseChange Ω)
    (hd : ∀ t, AbelianVariety.End.toHom
        (𝒥Z'.autAction Ω q'.basePointΩ (Additive.toMul (deckTate q' t))) ≫ i.hom =
      i.hom ≫ AbelianVariety.End.toHom
        (𝒥Z.autAction Ω q.basePointΩ (Additive.toMul (deckTate q (e t))))) :
    AbelianVariety.End.toHom (projectorNum q' 𝒥Z' W') ≫ i.hom =
      i.hom ≫ AbelianVariety.End.toHom (projectorNum q 𝒥Z W) := by
  let S := levelSubmodule 𝒥 z 𝒢 hV p b n
  let S' := levelSubmodule 𝒥' z' 𝒢' hV' p b n
  have hS : S'.map e.toLinearMap = S := by
    unfold S' S levelSubmodule
    rw [Submodule.map_sup, Submodule.map_pointwise_smul, Submodule.map_pointwise_smul,
      hL, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  let d := Submodule.Quotient.equiv S' S e hS
  have hw : (wImage 𝒢' hV' p b n W').map d.toLinearMap = wImage 𝒢 hV p b n W := by
    have hc : d.toLinearMap.comp S'.mkQ = S.mkQ.comp e.toLinearMap := rfl
    change ((((p : ℤ_[p]) ^ (b - 1)) • W').map S'.mkQ).map d.toLinearMap =
      (((p : ℤ_[p]) ^ (b - 1)) • W).map S.mkQ
    rw [← Submodule.map_comp, hc, Submodule.map_comp, Submodule.map_pointwise_smul, hW]
  let u := (d.ofSubmodules _ _ hw).toEquiv
  have hd' (x : levelQuot 𝒥' z' 𝒢' hV' p b n) :
      AbelianVariety.End.congr i (𝒥Z'.autAction Ω q'.basePointΩ (Additive.toMul (deckQuot q' x))) =
      𝒥Z.autAction Ω q.basePointΩ (Additive.toMul (deckQuot q (d x))) := by
    obtain ⟨t, rfl⟩ := S'.mkQ_surjective x
    exact (end_congr_eq i _ _).mpr (hd t)
  apply (end_congr_eq i _ _).mp
  unfold projectorNum
  simp only [map_sub, map_zsmul, _root_.map_one, ← finsum_set_coe_eq_finsum_mem,
    AddEquivClass.map_finsum]
  rw [Nat.card_congr u]
  congr 1
  exact finsum_eq_of_bijective u u.bijective fun x ↦ hd' x.val

variable [Algebra k K] [IsScalarTower k K Ω]

private theorem avTower_naturality {A : AbelianVariety k} (f : A ⟶ A) :
    Hom.baseChange (Hom.baseChange f K) Ω ≫ (avTowerIso K Ω A).hom =
      (avTowerIso K Ω A).hom ≫ Hom.baseChange f Ω := by
  apply Hom.toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_baseChange, toOverHom_avTowerIso_hom]
  exact towerIso_hom_naturality (Hom.toOverHom f)

/-- Compatibility of the geometric projectors implies that their images agree after
base change. Only the original projector needs an independent descent argument. -/
theorem imageAV_of_projectorNum
    (q : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : q.curve.AbelJacobiSystem)
    (q' : ZQuotient 𝒥' z' 𝒢' Ω hV' p b n) (𝒥Z' : q'.curve.AbelJacobiSystem)
    {W : Submodule ℤ_[p] (tate 𝒥 Ω p)} {W' : Submodule ℤ_[p] (tate 𝒥' Ω p)}
    (e : 𝒥Z'.J ≅ 𝒥Z.J.baseChange K)
    (hE : ∃ a : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω a = projectorNum q 𝒥Z W)
    (h : AbelianVariety.End.toHom (projectorNum q' 𝒥Z' W') ≫
          Hom.baseChange e.hom Ω ≫ (avTowerIso K Ω 𝒥Z.J).hom =
        (Hom.baseChange e.hom Ω ≫ (avTowerIso K Ω 𝒥Z.J).hom) ≫
          AbelianVariety.End.toHom (projectorNum q 𝒥Z W)) :
    Nonempty (imageAV q' 𝒥Z' W' ≅ (imageAV q 𝒥Z W).baseChange K) := by
  let a := Hom.baseChange (AbelianVariety.End.toHom (smallE q 𝒥Z W)) K
  let a' := AbelianVariety.End.ofHom (e.hom ≫ a ≫ e.inv)
  have he : AbelianVariety.End.toHom a' ≫ e.hom = e.hom ≫ a := by
    simp [a']
  have hb : AbelianVariety.End.baseChange 𝒥Z'.J Ω a' = projectorNum q' 𝒥Z' W' := by
    apply AbelianVariety.End.toHom_injective
    have : IsIso (Hom.baseChange e.hom Ω) :=
      inferInstanceAs (IsIso ((AbelianVariety.baseChangeFunctor (K := K) Ω).map e.hom))
    apply (cancel_mono (Hom.baseChange e.hom Ω ≫ (avTowerIso K Ω 𝒥Z.J).hom)).mp
    rw [h, AbelianVariety.End.toHom_baseChange, ← Category.assoc, ← Hom.baseChange_comp,
      he, Hom.baseChange_comp, Category.assoc, Category.assoc]
    unfold a
    rw [avTower_naturality, ← AbelianVariety.End.toHom_baseChange, baseChange_smallE q 𝒥Z W hE]
  have hs : smallE q' 𝒥Z' W' = a' := by
    apply AbelianVariety.End.toHom_injective
    apply AbelianVariety.baseChange_injective (L := Ω)
    rw [← AbelianVariety.End.toHom_baseChange, ← AbelianVariety.End.toHom_baseChange,
      baseChange_smallE q' 𝒥Z' W' ⟨a', hb⟩, hb]
  refine image_iso_of_baseChange (imageProj q 𝒥Z W) (imageIncl q 𝒥Z W)
    (imageProj q' 𝒥Z' W') (imageIncl q' 𝒥Z' W') e ?_ (surjective_imageProj q 𝒥Z W)
    (isClosedImmersion_imageIncl q 𝒥Z W) (surjective_imageProj q' 𝒥Z' W')
    (isClosedImmersion_imageIncl q' 𝒥Z' W')
  rw [imageProj_imageIncl, imageProj_imageIncl, hs]
  exact he

end SectionConjecture.SplitPieces
