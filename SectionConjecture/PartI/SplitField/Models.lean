import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.PartI.SplitField.Point
import SectionConjecture.Foundations.IntSubringDVR
import SectionConjecture.Standard.NeronMapping

/-! # Good models over a finite extension and invariance of the p-rank (draft §4) -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.SplitPieces

open LocalCover SmoothProjCurve

private theorem residueFieldMap_isIntegral {k K : Type} [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] {O : ValuationSubring k} {W : ValuationSubring K}
    (hW : W.comap (algebraMap k K) = O) :
    (SAVGoodModel.residueFieldMap (algebraMap k K) hW).IsIntegral := by
  let := FundamentalInequality.residueAlgebra hW
  have := FundamentalInequality.finiteDimensional hW
  exact fun x ↦ Algebra.IsIntegral.isIntegral (R := IsLocalRing.ResidueField O) x

section Models

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {O : ValuationSubring k} {W : ValuationSubring K}

variable (hW : W.comap (algebraMap k K) = O)

local notation "φ" => algebraMap k K
local notation "G" => baseChangeOver k K

private abbrev baseChangeAVIso (A : SAV.AbVar k) :
    (G).obj A.sch ≅ (A.baseChange K).sch :=
  Iso.refl _

private instance (A : SAV.AbVar k) : IsMonHom (baseChangeAVIso (K := K) A).hom :=
  inferInstanceAs (IsMonHom (𝟙 _))

variable {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}

private def localGoodModelsOfAbelianScheme [IsDiscreteValuationRing O]
    (𝒞 : X.GoodModel O) (ℬ : (ofTC 𝒥.J).GoodModel O) :
    GoodModels 𝒥 z O :=
  let h := ℬ.existsUnique_lift (X := 𝒞.sch) (𝒞.generic.hom ≫
    (curveSelfIso (X := X)).inv ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom)
  ⟨𝒞, ℬ, Classical.choose h, (Classical.choose_spec h).1⟩

/-- The good models obtained by extension of the valuation ring. -/
def baseChangeLocalGoodModelsOfComap [IsDiscreteValuationRing W] (𝒢 : GoodModels 𝒥 z O) :
    GoodModels (𝒥.baseChange K) (baseChangeLocalPoint K z) W :=
  localGoodModelsOfAbelianScheme
    (𝒢.curve.baseChange φ hW (X.baseChangeCurve K) (Iso.refl _))
    (SAVGoodModel.baseChange 𝒢.jac φ hW ((ofTC 𝒥.J).baseChange K)
      (baseChangeAVIso (K := K) (ofTC 𝒥.J)))

end Models

section Padic

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (K : IntermediateField k ℂ_[p])

/-- The place of an intermediate field restricts to the given place of the ground field. -/
theorem placeSubring_comap_intermediateField :
    (placeSubring p (algebraMap K ℂ_[p])).comap (algebraMap k K) =
      placeSubring p (algebraMap k ℂ_[p]) := by
  rw [SAVGoodModel.placeSubring_comap, ← IsScalarTower.algebraMap_eq]

variable [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
  [FiniteDimensional k K]

private theorem isDiscreteValuationRing_placeSubring_intermediateField :
    IsDiscreteValuationRing (placeSubring p (algebraMap K ℂ_[p])) := by
  let L := K.restrictScalars ℚ_[p]
  have : FiniteDimensional ℚ_[p] L := FiniteDimensional.trans ℚ_[p] k K
  have hnorm (x : ℚ_[p]) (hx : x ≠ 0) : ∃ m : ℤ,
      ‖algebraMap ℚ_[p] ℂ_[p] x‖ = (p : ℝ) ^ m :=
    ⟨-x.valuation, (PadicComplex.norm_extends' p x).trans (Padic.norm_eq_zpow_neg_valuation hx)⟩
  exact CpExt.isDiscreteValuationRing_intSubring hnorm L

variable {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))

/-- The base-changed local good models at the place of a subfield of `ℂ_p`. -/
def baseChangeLocalGoodModels :
    GoodModels (𝒥.baseChange K) (baseChangeLocalPoint K z)
      (placeSubring p (algebraMap K ℂ_[p])) :=
  have := isDiscreteValuationRing_placeSubring_intermediateField p K
  baseChangeLocalGoodModelsOfComap (placeSubring_comap_intermediateField p K) 𝒢

/-- The good models obtained by passing to a finite extension have the same `p`-rank
(draft §4, splitlocal.tex l.99–117). -/
theorem baseChangeLocalGoodModels_pRank :
    (baseChangeLocalGoodModels p K 𝒢).jac.pRank p = 𝒢.jac.pRank p := by
  change (SAVGoodModel.baseChange 𝒢.jac (algebraMap k K)
    (placeSubring_comap_intermediateField p K) ((ofTC 𝒥.J).baseChange K)
    (baseChangeAVIso (K := K) (ofTC 𝒥.J))).pRank p = 𝒢.jac.pRank p
  exact SAVGoodModel.pRank_baseChange 𝒢.jac (algebraMap k K) (placeSubring_comap_intermediateField p K)
      ((ofTC 𝒥.J).baseChange K) (baseChangeAVIso (K := K) (ofTC 𝒥.J))
      (residueFieldMap_isIntegral (placeSubring_comap_intermediateField p K)) p

end Padic

end SectionConjecture.SplitPieces
