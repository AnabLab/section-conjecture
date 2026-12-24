import SectionConjecture.PartI.SplitField.Models
import SectionConjecture.PartI.SplitField.Factor
import SectionConjecture.PartI.SplitField.Translation
import SectionConjecture.PartI.SplitField.Multiplicative
import SectionConjecture.PartI.BoundedDifferent

/-! # Invariance of the local factors under a finite extension (draft §4) -/

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture.SplitPieces

open LocalCover SplitLocal

/-- Passing to a finite extension leaves the multiplicative Tate submodule
unchanged (draft §4, lines 99–117). Inertia gives one containment and the
unchanged p-rank gives equality. -/
theorem map_multTate_baseChange (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K] {X : SmoothProjCurve k}
    {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
    (𝒢 : LocalCover.GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) :
    (Standard.multTate (ofTC (𝒥.baseChange K).J) (PadicComplexInt p) p).map
        (baseChangeTateEquiv p K 𝒥).toLinearMap =
      Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let e := baseChangeTateEquiv p K 𝒥
  let S := Standard.multTate (ofTC (𝒥.baseChange K).J) (PadicComplexInt p) p
  have hle : Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ≤ S.map e.toLinearMap := by
    intro t ht
    refine ⟨e.symm t, mem_multTate_baseChange p K 𝒥 ?_, e.apply_symm_apply t⟩
    change e (e.symm t) ∈ _
    rwa [e.apply_symm_apply]
  refine le_antisymm (le_multTate_of_finrank_le _ _ _ hle ?_) hle
  have : IsScalarTower ℚ_[p] K ℂ_[p] := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] k K, ← IsScalarTower.algebraMap_apply k K ℂ_[p],
      ← IsScalarTower.algebraMap_apply ℚ_[p] k ℂ_[p]]
  have : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  rw [← (Submodule.equivMapOfInjective e.toLinearMap e.injective S).finrank_eq]
  unfold S
  rw [Standard.finrank_multTate p _ (baseChangeLocalGoodModels p K 𝒢).jac rfl,
    Standard.finrank_multTate p _ 𝒢.jac rfl, baseChangeLocalGoodModels_pRank]

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))

/-- The projector for the submodule `W = T_mult + pL` is defined over the
ground field (draft §4, lines 37–40 and 72–74). -/
theorem exists_smallE_local {b n : ℕ}
    (q : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
    (𝒥Z : q.curve.AbelJacobiSystem) :
    ∃ a : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J ℂ_[p] a =
        projectorNum q 𝒥Z (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
          (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) := by
  refine exists_smallE_descent q 𝒥Z _ (fun σ _ ht ↦
    𝒢.jac.map_mem_connectedTate_padic p (comap_padicComplexInt p) σ ht) ?_
  intro σ w hw
  obtain ⟨y, hy, x, hx, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [map_add, map_smul]
  exact Submodule.add_mem_sup (Standard.galoisTate_mem_multTate σ hy)
    (Submodule.smul_mem_pointwise_smul _ _ _
      (𝒢.jac.map_mem_connectedTate_padic p (comap_padicComplexInt p) σ hl))

/-- Passing to the given finite extension preserves every image `B_n`
constructed from the local submodules (draft §4, lines 52–74 and 99–117). -/
theorem exists_imageAV_baseChange (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    (hL : (connected (𝒥.baseChange K) (baseChangeLocalPoint K z) (baseChangeLocalGoodModels p K 𝒢)
      (comap_padicComplexInt p) p).map (baseChangeTateEquiv p K 𝒥).toLinearMap =
        connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)
    {b n : ℕ} (q : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
    (𝒥Z : q.curve.AbelJacobiSystem) :
    ∃ (q' : ZQuotient (𝒥.baseChange K) (baseChangeLocalPoint K z) (baseChangeLocalGoodModels p K 𝒢)
        ℂ_[p] (comap_padicComplexInt p) p b n) (𝒥Z' : q'.curve.AbelJacobiSystem),
      Nonempty (imageAV q' 𝒥Z'
          (Standard.multTate (ofTC (𝒥.baseChange K).J) (PadicComplexInt p) p ⊔
            (p : ℤ_[p]) • connected (𝒥.baseChange K) (baseChangeLocalPoint K z)
              (baseChangeLocalGoodModels p K 𝒢) (comap_padicComplexInt p) p) ≅
        (imageAV q 𝒥Z (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
          (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)).baseChange K) := by
  let 𝒢' := baseChangeLocalGoodModels p K 𝒢
  have : IsScalarTower ℚ_[p] K ℂ_[p] := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] k K, ← IsScalarTower.algebraMap_apply k K ℂ_[p],
      ← IsScalarTower.algebraMap_apply ℚ_[p] k ℂ_[p]]
  have : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  obtain ⟨q₀⟩ := nonempty_ZQuotient (𝒢 := 𝒢') (p := p) (b := b) (n := n)
    (hV := comap_padicComplexInt p) (fun σ _ ht ↦
      𝒢'.jac.map_mem_connectedTate_padic p (comap_padicComplexInt p) σ ht)
  refine exists_imageAV_iso_of_cover_iso q 𝒥Z q₀ (baseChangeTateEquiv p K 𝒥)
    hL ?_ (exists_smallE_local p 𝒢 q 𝒥Z) (coverBaseChangeIso K 𝒥 z _)
    (geometricCoverIso K 𝒥 z ℂ_[p] _) ?_ rfl
  · rw [Submodule.map_sup, Submodule.map_pointwise_smul, hL, map_multTate_baseChange p K 𝒢]
  · intro t
    exact geometricCoverIso_translateT K 𝒥 z _ _ rfl

end SectionConjecture.SplitPieces
