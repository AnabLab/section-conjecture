import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.DeckAction

/-! # Action of geometric automorphisms in a tower of fields (draft §4) -/

namespace SectionConjecture.SmoothProjCurve.AbelJacobiSystem

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

private theorem autAction_intertwine {k K Ω : Type} [Field k] [Field K] [Field Ω]
    [Algebra k Ω] [Algebra K Ω] {Y : SmoothProjCurve k} {Y' : SmoothProjCurve K}
    (𝒥 : Y.AbelJacobiSystem) (𝒥' : Y'.AbelJacobiSystem)
    (c : Y'.baseChange Ω ≅ Y.baseChange Ω) (i : 𝒥'.J.baseChange Ω ≅ 𝒥.J.baseChange Ω)
    (h : ∀ x : Y'.Point Ω, 𝒥'.abelJacobi Ω x ≫ Hom.toOverHom i.hom =
      c.hom ≫ 𝒥.abelJacobi Ω (x ≫ c.hom))
    (y' : Y'.Point Ω) (y : Y.Point Ω) (σ' : Aut (Y'.baseChange Ω)) (σ : Aut (Y.baseChange Ω))
    (hσ : σ'.hom ≫ c.hom = c.hom ≫ σ.hom) :
    AbelianVariety.End.toHom (𝒥'.autAction Ω y' σ') ≫ i.hom =
      i.hom ≫ AbelianVariety.End.toHom (𝒥.autAction Ω y σ) := by
  rw [autAction_eq 𝒥 Ω y (y' ≫ c.hom), autAction_apply, autAction_apply]
  apply (𝒥'.isAlbanese Ω y').hom_ext
  rw [Hom.toOverHom_comp, Hom.toOverHom_comp, abelJacobi_pushforwardAt_assoc,
    h (y' ≫ σ'.hom), ← Category.assoc (𝒥'.abelJacobi Ω y'), h y', Category.assoc c.hom,
    abelJacobi_pushforwardAt 𝒥 𝒥 Ω σ.hom (y' ≫ c.hom), Category.assoc y' σ'.hom, hσ,
    ← Category.assoc y', ← Category.assoc σ'.hom, hσ, Category.assoc]

/-- **Deck actions commute with base change of Jacobians.** If `σ'` on `(Y_K)_Ω` and `σ` on `Y_Ω`
correspond under `(Y_K)_Ω ≅ Y_Ω`, then `σ'_*` on `(J_K)_Ω` and `σ_*` on `J_Ω` correspond under
`(J_K)_Ω ≅ J_Ω`. Both sides are checked against the Albanese property of `(J_K)_Ω` at `y'`, after
moving the base point of the action of `σ` to the image of `y'` in `Y_Ω` (`autAction_eq`). -/
theorem autAction_baseChange_avTowerIso {k : Type} [Field k] {Y : SmoothProjCurve k}
    (𝒥 : Y.AbelJacobiSystem) (K Ω : Type) [Field K] [Algebra k K] [Field Ω] [Algebra K Ω]
    [Algebra k Ω] [IsScalarTower k K Ω] (y' : (Y.baseChangeCurve K).Point Ω)
    (y : Y.Point Ω) (σ' : Aut ((Y.baseChangeCurve K).baseChange Ω))
    (σ : Aut (Y.baseChange Ω))
    (hσ : σ'.hom ≫ (curveTowerIso K Ω Y).hom = (curveTowerIso K Ω Y).hom ≫ σ.hom) :
    AbelianVariety.End.toHom ((𝒥.baseChange K).autAction Ω y' σ') ≫
        (avTowerIso K Ω 𝒥.J).hom =
      (avTowerIso K Ω 𝒥.J).hom ≫ AbelianVariety.End.toHom (𝒥.autAction Ω y σ) := by
  refine autAction_intertwine 𝒥 (𝒥.baseChange K) (curveTowerIso K Ω Y)
    (avTowerIso K Ω 𝒥.J) ?_ y' y σ' σ hσ
  intro x
  rw [baseChange_abelJacobi]
  change 𝒥.baseChangeAbelJacobi K Ω x ≫ Hom.toOverHom (avTowerIso K Ω 𝒥.J).hom = _
  rw [baseChangeAbelJacobi, Category.assoc, Category.assoc,
    ← Hom.toOverHom_comp, Iso.inv_hom_id, Hom.toOverHom_id, Category.comp_id]

end SectionConjecture.SmoothProjCurve.AbelJacobiSystem
