import SectionConjecture.PartI.SplitField.Action
import SectionConjecture.PartI.SplitField.Projector
import SectionConjecture.PartI.SplitField.Quotient

/-! # Base change of the image of the projector on the quotient curve (draft §4) -/

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture.SplitPieces

open LocalCover SplitLocal SmoothProjCurve AbelianVariety

variable {Ω : Type} [Field Ω]
variable {k K : Type} [Field k] [Field K] [Algebra k Ω] [Algebra K Ω]
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {X' : SmoothProjCurve K} {𝒥' : X'.AbelJacobiSystem} {z' : X'.Point K}
  {O' : ValuationSubring K} {𝒢' : GoodModels 𝒥' z' O'}
  {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O}
  {hV' : V.comap (algebraMap K Ω) = O'} {p : ℕ} [Fact p.Prime] {b n : ℕ}


variable [Algebra k K] [IsScalarTower k K Ω]

/-- Comparison of the factors cut out by `smallE`. The quotient is transported
along the equivariant identification of the covers. Its deck action then gives
the same projector on the base-changed Jacobian (draft §4, lines 52–74). -/
theorem exists_imageAV_iso_of_cover_iso
    (q : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : q.curve.AbelJacobiSystem)
    (q₀ : ZQuotient 𝒥' z' 𝒢' Ω hV' p b n)
    {W : Submodule ℤ_[p] (tate 𝒥 Ω p)} {W' : Submodule ℤ_[p] (tate 𝒥' Ω p)}
    (e : tate 𝒥' Ω p ≃ₗ[ℤ_[p]] tate 𝒥 Ω p)
    (hL : (connected 𝒥' z' 𝒢' hV' p).map e.toLinearMap = connected 𝒥 z 𝒢 hV p)
    (hW : W'.map e.toLinearMap = W)
    (hE : ∃ a : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω a = projectorNum q 𝒥Z W)
    (d : cover 𝒥' z' (p ^ n) ≅ (baseChangeOver k K).obj (cover 𝒥 z (p ^ n)))
    (c : (baseChangeOver K Ω).obj (cover 𝒥' z' (p ^ n)) ≅
      (baseChangeOver k Ω).obj (cover 𝒥 z (p ^ n)))
    (hc : ∀ t, translateT 𝒥' z' (torsionPoint 𝒥' p n t) ≫ c.hom =
      c.hom ≫ translateT 𝒥 z (torsionPoint 𝒥 p n (e t)))
    (hd : c.hom = (baseChangeOver K Ω).map d.hom ≫ (towerIso K Ω (cover 𝒥 z (p ^ n))).hom) :
    ∃ (q' : ZQuotient 𝒥' z' 𝒢' Ω hV' p b n) (𝒥Z' : q'.curve.AbelJacobiSystem),
      Nonempty (imageAV q' 𝒥Z' W' ≅ (imageAV q 𝒥Z W).baseChange K) := by
  let Y := q.curve.baseChangeCurve K
  let π : cover 𝒥' z' (p ^ n) ⟶ Y.toOver := d.hom ≫ (baseChangeOver k K).map q.π
  let i : Y.baseChange Ω ≅ q.curve.baseChange Ω := curveTowerIso K Ω q.curve
  have hπ : (baseChangeOver K Ω).map π ≫ i.hom = c.hom ≫ (baseChangeOver k Ω).map q.π := by
    rw [hd, Category.assoc, ← towerIso_hom_naturality, ← Category.assoc, ← Functor.map_comp]
    rfl
  have hS : (levelSubmodule 𝒥' z' 𝒢' hV' p b n).map e.toLinearMap =
      levelSubmodule 𝒥 z 𝒢 hV p b n := by
    unfold levelSubmodule
    rw [Submodule.map_sup, Submodule.map_pointwise_smul, Submodule.map_pointwise_smul,
      hL, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  have hinv := invariant_of_cover_iso q e hS c hc π i hπ
  let q' : ZQuotient 𝒥' z' 𝒢' Ω hV' p b n :=
    { curve := Y
      π := π
      invariant := hinv
      descΩ := descΩ_of_cover_iso q e hS c hc π i hπ
      desc := q₀.desc_of_descΩ π hinv (descΩ_of_cover_iso q e hS c hc π i hπ) }
  let 𝒥Z' : q'.curve.AbelJacobiSystem := 𝒥Z.baseChange K
  refine ⟨q', 𝒥Z', imageAV_of_projectorNum q 𝒥Z q' 𝒥Z' (Iso.refl _) hE ?_⟩
  erw [Iso.refl_hom, Hom.baseChange_id, Category.id_comp]
  refine projectorNum_of_deckTate q 𝒥Z q' 𝒥Z' e hL hW (avTowerIso K Ω 𝒥Z.J) ?_
  intro t
  exact 𝒥Z.autAction_baseChange_avTowerIso K Ω q'.basePointΩ q.basePointΩ _ _
    (deckTate_of_cover_iso q e c hc q' i hπ t)

end SectionConjecture.SplitPieces
