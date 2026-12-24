import OAI.NumberTheory.PiExponent.Geometry.CurveModelGenericPoint
import OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationDimension

/-!
# Normalizing the projective line in a separably generated function field

For the smooth curve model used in Corollary 9.4 and for divisibility of
the degree-zero Picard group, we use the parameter curve of openai/math.
Its two charts, gluing and generic point work in every characteristic.
The finiteness and regularity arguments in `CurveNormalizationLocalRing`
and `CurveNormalizationProper` use characteristic zero for separability.
Here we require separability only over the chosen rational subfield.
-/

namespace SectionConjecture.CurveModel

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.PiExponent
open OAI.PiExponent.CurveNormalizationModel OAI.PiExponent.CurveZeroPole
open scoped Polynomial

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
variable (t : F) (ht : Transcendental K t)

/-- For the curve model used in Draft Corollary 9.4, a separating parameter induces
a separable extension of the rational function field. -/
theorem parameter_isSeparable [Algebra.IsSeparable (IntermediateField.adjoin K {t}) F] :
    let := parameterAlgebra t ht
    Algebra.IsSeparable (RatFunc K) F := by
  let := parameterAlgebra t ht
  exact (Algebra.IsSeparable.iff_of_equiv_equiv
    (RatFunc.algEquivOfTranscendental t ht).toRingEquiv (RingEquiv.refl F) rfl).mpr
      inferInstance

variable [FiniteDimensional (IntermediateField.adjoin K {t}) F]
variable [Algebra.IsSeparable (IntermediateField.adjoin K {t}) F]

/-- The affine normalization chart for Draft Corollary 9.4 is finite over the
polynomial chart when the parameter is separating. -/
theorem chart_finite : IsFinite (parameterChartProjection t ht) := by
  let := parameterAlgebra t ht
  let := parameterPolynomialAlgebra t ht
  let := parameter_scalarTower t ht
  let := parameter_finite t ht
  let := parameter_isSeparable t ht
  rw [parameterChartProjection, IsFinite.SpecMap_iff]
  change (algebraMap K[X] (parameterChart t ht)).Finite
  rw [RingHom.finite_algebraMap]
  infer_instance

/-- The affine normalization chart for Draft Corollary 9.4 has a Dedekind
coordinate ring when the parameter is separating. -/
theorem chart_dedekind : IsDedekindDomain (parameterChart t ht) := by
  let := parameterAlgebra t ht
  let := parameterPolynomialAlgebra t ht
  let := parameter_scalarTower t ht
  let := parameter_finite t ht
  let := parameter_isSeparable t ht
  infer_instance

/-- Both affine chart projections are finite for a separating parameter. -/
theorem projection_finite : IsFinite (parameterCurveProjection t ht) := by
  let : FiniteDimensional (IntermediateField.adjoin K {t⁻¹}) F :=
    (adjoin_inverse_eq (F := K) t).symm ▸ inferInstance
  let : Algebra.IsSeparable (IntermediateField.adjoin K {t⁻¹}) F :=
    (adjoin_inverse_eq (F := K) t).symm ▸ inferInstance
  let hAffine :=
    IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop.{u}
  let : IsZariskiLocalAtTarget (@IsFinite.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hAffine
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsFinite.{u})
    (ProjectiveLine.affineChartCover K)
  intro i
  cases i
  · change IsFinite (Limits.pullback.snd (parameterCurveProjection t ht)
      (ProjectiveLine.chartMap K false))
    rw [← (zeroChartProjection_isPullback t ht).isoPullback_inv_snd]
    let := chart_finite t ht
    infer_instance
  · change IsFinite (Limits.pullback.snd (parameterCurveProjection t ht)
      (ProjectiveLine.chartMap K true))
    rw [← (infinityChartProjection_isPullback t ht).isoPullback_inv_snd]
    let := chart_finite t⁻¹ (transcendental_inverse t ht)
    infer_instance

private theorem stalkDVR_of_chart {X : Scheme.{u}} [IsIntegral X]
    {A : Type u} [CommRing A] [IsDedekindDomain A]
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (q : PrimeSpectrum A)
    (e : X.presheaf.stalk (j q) ≅ CommRingCat.of (Localization.AtPrime q.asIdeal))
    (hq : j q ≠ genericPoint X) :
    IsDiscreteValuationRing (X.presheaf.stalk (j q)) := by
  have hn : q.asIdeal ≠ ⊥ := by
    intro h
    have he : q = genericPoint (Spec (.of A)) := by
      rw [genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext h
    exact hq ((congrArg j.base he).trans (genericPoint_eq_of_isOpenImmersion j))
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    A hn (Localization.AtPrime q.asIdeal)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    e.commRingCatIsoToRingEquiv.symm

/-- All nongeneric stalks of the glued curve are discrete valuation rings. -/
theorem stalkDVR (x : parameterCurve t ht) (hx : x ≠ genericPoint (parameterCurve t ht)) :
    IsDiscreteValuationRing ((parameterCurve t ht).presheaf.stalk x) := by
  rcases parameterCurve_twoChartCover t ht x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · let := chart_dedekind t ht
    exact stalkDVR_of_chart (zeroChartInclusion t ht) q (zeroChartStalkIso t ht q) hx
  · let : FiniteDimensional (IntermediateField.adjoin K {t⁻¹}) F :=
      (adjoin_inverse_eq (F := K) t).symm ▸ inferInstance
    let : Algebra.IsSeparable (IntermediateField.adjoin K {t⁻¹}) F :=
      (adjoin_inverse_eq (F := K) t).symm ▸ inferInstance
    let := chart_dedekind t⁻¹ (transcendental_inverse t ht)
    exact stalkDVR_of_chart (infinityChartInclusion t ht) q (infinityChartStalkIso t ht q) hx

/-- A point of the zero chart above the origin differs from the generic point. -/
private theorem exists_nongeneric :
    ∃ x : parameterCurve t ht, x ≠ genericPoint (parameterCurve t ht) := by
  let := parameterAlgebra t ht
  let := parameterPolynomialAlgebra t ht
  let := parameter_scalarTower t ht
  let := parameter_finite t ht
  let := parameter_isSeparable t ht
  let A := parameterChart t ht
  let : Module.IsTorsionFree K[X] A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective K F)
  obtain ⟨q⟩ := (inferInstance : Nonempty ((zeroPrime K).primesOver A))
  let z : PrimeSpectrum A := ⟨q.val, q.property.1⟩
  have hz : z.asIdeal ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot K) q.property
  refine ⟨zeroChartInclusion t ht z, fun he => hz ?_⟩
  have heq : z = genericPoint (Spec (.of A)) :=
    (zeroChartInclusion t ht).isOpenEmbedding.injective
      (he.trans (genericPoint_eq_of_isOpenImmersion (zeroChartInclusion t ht)).symm)
  rw [heq, genericPoint_eq_bot_of_affine]
  rfl

/-- The stalks have dimension at most one, and there is a proper specialization. -/
theorem dimension_eq_one : topologicalKrullDim (parameterCurve t ht) = 1 := by
  let X := parameterCurve t ht
  change Order.krullDim (IrreducibleCloseds X) = 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  apply le_antisymm
  · rw [Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun x => ?_
    have h : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
      by_cases hx : x = genericPoint X
      · subst x
        change Ring.KrullDimLE 1 X.functionField
        infer_instance
      · let := stalkDVR t ht x hx
        infer_instance
    have hs : ringKrullDim (X.presheaf.stalk x) ≤ 1 := Ring.krullDimLE_iff.mp h
    simpa only [ringKrullDim_stalk_eq_coheight] using hs
  · obtain ⟨x, hx⟩ := exists_nongeneric t ht
    refine Order.one_le_krullDim_iff.mpr ⟨x, genericPoint X, lt_of_le_not_ge
      (Scheme.le_iff_specializes.mpr (genericPoint_specializes x)) ?_⟩
    exact fun h => hx ((Scheme.le_iff_specializes.mp h).antisymm (genericPoint_specializes x)).eq

end SectionConjecture.CurveModel
