import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.PartI.SplitField.Point
import SectionConjecture.Foundations.IntSubringDVR
import SectionConjecture.Standard.NeronMapping
import SectionConjecture.PartI.SplitNear.ModelComparison
import SectionConjecture.PartI.SplitField.Multiplicative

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

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
  [FiniteDimensional k K] in
/-- For the extended field we take a model whose reduction kernels are identified over
`ℂ_p`. Its existence follows from the comparison with the pullback of the original model. -/
private theorem exists_model_comparison :
    ∃ ℬ : ((ofTC 𝒥.J).baseChange K).GoodModel (placeSubring p (algebraMap K ℂ_[p])),
      ∀ (I : Ideal (PadicComplexInt p)) (x : (ofTC 𝒥.J).Point ℂ_[p]),
        ℬ.reductionMod (comap_padicComplexInt p) I
            ((AV.baseChangePointEquiv (k := K) (ofTC 𝒥.J) ℂ_[p]).symm x) = 0 ↔
          𝒢.jac.reductionMod (comap_padicComplexInt p) I x = 0 :=
  SplitLocal.exists_goodModel_baseChange_reductionMod_eq_zero_iff 𝒢.jac
    (placeSubring_comap_intermediateField p K) (comap_padicComplexInt p)
    (comap_padicComplexInt p)

/-- The base-changed local good models at the place of a subfield of `ℂ_p`. -/
def baseChangeLocalGoodModels :
    GoodModels (𝒥.baseChange K) (baseChangeLocalPoint K z)
      (placeSubring p (algebraMap K ℂ_[p])) :=
  have := isDiscreteValuationRing_placeSubring_intermediateField p K
  localGoodModelsOfAbelianScheme
    (𝒢.curve.baseChange (algebraMap k K) (placeSubring_comap_intermediateField p K)
      (X.baseChangeCurve K) (Iso.refl _)) (exists_model_comparison p K 𝒢).choose

/-- The good models obtained by passing to a finite extension have the same `p`-rank
(draft §4, splitlocal.tex l.99–117). -/
theorem baseChangeLocalGoodModels_pRank :
    (baseChangeLocalGoodModels p K 𝒢).jac.pRank p = 𝒢.jac.pRank p := by
  have := isDiscreteValuationRing_placeSubring_intermediateField p K
  refine ((baseChangeLocalGoodModels p K 𝒢).jac.pRank_eq
    (baseChangeLocalGoodModelsOfComap (placeSubring_comap_intermediateField p K) 𝒢).jac p).trans ?_
  change (SAVGoodModel.baseChange 𝒢.jac (algebraMap k K)
    (placeSubring_comap_intermediateField p K) ((ofTC 𝒥.J).baseChange K)
    (baseChangeAVIso (K := K) (ofTC 𝒥.J))).pRank p = 𝒢.jac.pRank p
  exact SAVGoodModel.pRank_baseChange 𝒢.jac (algebraMap k K) (placeSubring_comap_intermediateField p K)
      ((ofTC 𝒥.J).baseChange K) (baseChangeAVIso (K := K) (ofTC 𝒥.J))
      (residueFieldMap_isIntegral (placeSubring_comap_intermediateField p K)) p

end Padic

end SectionConjecture.SplitPieces

namespace SectionConjecture.SplitLocal

private theorem mem_connectedTate_iff {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {O : ValuationSubring k} {W : ValuationSubring Ω} {A : SAV.AbVar k} (𝒜 : A.GoodModel O)
    (hW : W.comap (algebraMap k Ω) = O) {p : ℕ} [Fact p.Prime]
    {t : TauCeti.TateModule p (A.Point Ω)} :
    t ∈ 𝒜.connectedTate hW p ↔
      ∀ n : ℕ, 𝒜.reduction hW (TauCeti.TateModule.proj n t : A.Point Ω) = 0 := by
  change 𝒜.tateReduction hW p t = 0 ↔ _
  constructor
  · intro ht n
    exact congrArg (fun u : 𝒜.SpecialTate hW p ↦
      (TauCeti.TateModule.proj n u : 𝒜.PointOf (residueMap hW))) ht
  · intro ht
    exact TauCeti.TateModule.ext fun n ↦ Subtype.ext (ht n)

private theorem connectedTate_iff_of_reduction {k F Ω : Type} [Field k] [Field F] [Field Ω]
    [Algebra k Ω] [Algebra F Ω] {O : ValuationSubring k} {V : ValuationSubring F}
    {W : ValuationSubring Ω} {A : SAV.AbVar k} {B : SAV.AbVar F} (𝒜 : A.GoodModel O)
    (ℬ : B.GoodModel V) (hA : W.comap (algebraMap k Ω) = O)
    (hB : W.comap (algebraMap F Ω) = V) {p : ℕ} [Fact p.Prime]
    (e : B.Point Ω ≃+ A.Point Ω)
    (he : ∀ (I : Ideal W) (x : A.Point Ω), ℬ.reductionMod hB I (e.symm x) = 0 ↔
      𝒜.reductionMod hA I x = 0)
    (t : TauCeti.TateModule p (B.Point Ω)) :
    t ∈ ℬ.connectedTate hB p ↔
      Standard.tateCongr p e t ∈ 𝒜.connectedTate hA p := by
  have hh (x : B.Point Ω) : ℬ.reduction hB x = 0 ↔ 𝒜.reduction hA (e x) = 0 := by
    have h := he (IsLocalRing.maximalIdeal W) (e x)
    rw [e.symm_apply_apply] at h
    exact h
  exact (mem_connectedTate_iff ℬ hB (t := t)).trans
    ((forall_congr' fun n => hh (TauCeti.TateModule.proj n t)).trans
      (mem_connectedTate_iff 𝒜 hA
        (t := TauCeti.TateModule.mapLinearMap e.toAddMonoidHom t)).symm)

end SectionConjecture.SplitLocal

namespace SectionConjecture.SplitPieces

open SplitLocal LocalCover

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
  (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem}
  {z : X.Point k} (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))

/-- The connected Tate submodules of the two Jacobians correspond under the Tate module
equivalence (draft §4, splitlocal.tex l.15–21 and l.115–117). -/
theorem connected_baseChange_iff (t : tate (𝒥.baseChange K) ℂ_[p] p) :
    t ∈ connected (𝒥.baseChange K) (baseChangeLocalPoint K z) (baseChangeLocalGoodModels p K 𝒢)
      (comap_padicComplexInt p) p ↔
      baseChangeTateEquiv p K 𝒥 t ∈ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p := by
  exact SplitLocal.connectedTate_iff_of_reduction (p := p) 𝒢.jac
    (exists_model_comparison p K 𝒢).choose (comap_padicComplexInt p) (comap_padicComplexInt p)
    (AV.baseChangePointEquiv (k := K) (ofTC 𝒥.J) ℂ_[p])
    (exists_model_comparison p K 𝒢).choose_spec t

/-- The connected submodules correspond under the Tate module equivalence. -/
theorem map_connected_baseChange :
    (connected (𝒥.baseChange K) (baseChangeLocalPoint K z) (baseChangeLocalGoodModels p K 𝒢)
      (comap_padicComplexInt p) p).map (baseChangeTateEquiv p K 𝒥).toLinearMap =
        connected 𝒥 z 𝒢 (comap_padicComplexInt p) p := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext t
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, connected_baseChange_iff,
    LinearEquiv.apply_symm_apply]

end SectionConjecture.SplitPieces
