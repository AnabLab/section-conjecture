import OAI.AlgebraicGeometry.FormalGeometry.Completion.Proper.FieldGeometricConnectedness
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
import OAI.AlgebraicGeometry.Smooth.Regular
import OAI.NumberTheory.PiExponent.Geometry.CurveModelGenericPoint
import OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationDimension
import OAI.NumberTheory.PiExponent.Geometry.CurveParameterFinite
import OAI.NumberTheory.ShaAV.Statement.AbVar
import TauCeti.FieldTheory.Separable.TranscendenceDegreeOne
import SectionConjecture.Curves.Places
import SectionConjecture.Foundations.Jacobian
import SectionConjecture.Standard.SeparatingParameter

/-!
# Smooth proper models of curve function fields

Draft Cor 9.4 (`cor:full`), last sentence, uses the Abel map on such a model.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory

/-- The proper model used in Draft Corollary 9.4 (`cor:full`) has full constant field:
properness makes global functions integral, and evaluation at the generic point embeds them
in the given function field. -/
private theorem curveModel_appTop_isIso {K F : Type} [Field K] [Field F] [Algebra K F]
    {X : Scheme} [IsIntegral X] (π : X ⟶ Spec (.of K)) [IsProper π]
    (η : Spec (.of F) ⟶ X) [Flat η]
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F)))
    (hclosed : ∀ x : F, IsAlgebraic K x → x ∈ (algebraMap K F).range) :
    IsIso π.appTop := by
  have : IsDominant η := η.isDominant_of_flat
  have : IsSchemeTheoreticallyDominant η := .of_isDominant η
  have : QuasiCompact (η ≫ π) := by
    rw [hη]
    infer_instance
  have : QuasiCompact η := QuasiCompact.of_comp η π
  let a : CommRingCat.of K ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop
  let b : Γ(X, ⊤) ⟶ CommRingCat.of F := η.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom
  have hb : Function.Injective b :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of F)).hom).injective.comp
      (η.app_injective ⊤)
  have hab : b.hom.comp a.hom = algebraMap K F := by
    change (a ≫ b).hom = _
    simp only [a, b, Category.assoc, ← Scheme.Hom.comp_appTop_assoc, hη,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  have ha : a.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed π
  have hsurj : Function.Surjective a := by
    intro s
    have hs := (ha s).map b.hom
    rw [hab] at hs
    change IsIntegral K (b s) at hs
    obtain ⟨c, hc⟩ := hclosed (b s) hs.isAlgebraic
    exact ⟨c, hb (show b.hom (a.hom c) = b.hom s by
      rw [← RingHom.comp_apply, hab]
      exact hc)⟩
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr ⟨a.hom.injective, hsurj⟩
  exact (isIso_comp_left_iff (Scheme.ΓSpecIso (.of K)).inv π.appTop).mp ‹IsIso a›

open OAI.PiExponent.CurveNormalizationModel
open OAI.AlgebraicGeometry.FormalGeometry.Completion
open Proper.FieldGeometricConnectedness.Construction SmoothGeometricIntegrality.Construction

/-- A curve function field over a perfect field has a smooth proper geometrically
integral model. For the Abel map in Corollary 9.4 and the divisibility of the Picard
group, choose a separating parameter and normalize the projective line in the given
function field. The global functions are integral over the full constant field, hence
constant. This gives geometric connectedness, and smoothness then gives geometric
integrality. See Stacks Project, Theorem 53.2.6 and Lemmas 53.2.8 and 33.8.6. -/
theorem IsCurveFunctionField.exists_smoothProjCurve_of_perfectField {K F : Type} [Field K] [PerfectField K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) :
    ∃ (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver), Flat η.left ∧ Mono η.left := by
  have : Algebra.EssFiniteType K F := IntermediateField.fg_top_iff.mp hF.fg
  obtain ⟨t, ht, hsep⟩ :=
    TauCeti.exists_transcendental_and_isSeparable_adjoin_of_perfectField hF.trdeg_eq_one
  have : FiniteDimensional (IntermediateField.adjoin K {t}) F :=
    OAI.PiExponent.CurveParameterFinite.finiteDimensional_adjoin_singleton K F
      hF.trdeg_eq_one.le ht
  let X := parameterCurve t ht
  let π := parameterCurveStructureMap t ht
  let η := parameterCurveGenericPoint t ht
  have hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
    parameterCurveGenericPoint_over_base t ht
  have : IsIntegral X := parameterCurve_isIntegral t ht
  have : IsProper π := by
    let := CurveModel.projection_finite t ht
    unfold π parameterCurveStructureMap
    infer_instance
  have : Smooth π := OAI.AlgebraicGeometry.Smooth.smooth_of_regular π fun x ↦ by
    by_cases hx : x = genericPoint X
    · subst x
      change IsRegularLocalRing X.functionField
      infer_instance
    · have := CurveModel.stalkDVR t ht x hx
      infer_instance
  obtain ⟨hflat, hmono⟩ : Flat η ∧ Mono η := by
    apply (Scheme.Hom.flat_mono_iff_generic η).mpr
    exact ⟨Scheme.Spec.mapIso (parameterCurveFunctionFieldEquiv t ht).toCommRingCatIso.op, rfl⟩
  have : IsIso π.appTop := curveModel_appTop_isIso π η hη hF.algClosed
  have : GeometricallyConnected π := proper_field_geometricallyConnected_of_appTop_isIso K π
  have : GeometricallyIntegral π := proper_smooth_geometricallyIntegral_of_geometricallyConnected π
  let C : SmoothProjCurve K :=
    { toOver := Over.mk π
      smooth := ‹Smooth π›
      proper := ‹IsProper π›
      geometricallyIntegral := ‹GeometricallyIntegral π›
      dim_eq_one := CurveModel.dimension_eq_one t ht }
  exact ⟨C, Over.homMk η hη, hflat, hmono⟩

/-- The characteristic-zero case of the smooth curve model theorem. The flat
monomorphism identifies the generic point with `Spec F` as used in Corollary 9.4. -/
theorem IsCurveFunctionField.exists_smoothProjCurve {K F : Type} [Field K] [CharZero K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) :
    ∃ (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver), Flat η.left ∧ Mono η.left := by
  exact hF.exists_smoothProjCurve_of_perfectField

end SectionConjecture
