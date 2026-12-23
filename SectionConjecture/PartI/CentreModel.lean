import SectionConjecture.PartI.TensorCentre
import SectionConjecture.PartI.PicardEvaluation

/-!
# Places and the geometric model

Identify prime divisors by reduction and compare the action on relative Abel values.
This supports the Abel tests in Lemma 9.3 (`lem:fibre`).
-/

namespace SectionConjecture.ConstantExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped TensorProduct

/-- After extending the constants of a smooth projective curve, the correspondence
of places with prime divisors is given by specialization of the generic point. -/
theorem exists_centre_model {K E k L : Type} [Field K] [Field E] [Algebra K E]
    [Field k] [Algebra K k] [IsAlgClosed k] [Field L] [Algebra k L]
    [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
    [IsFractionRing (k ⊗[K] E) L] (hL : TauCeti.IsFunctionField k L)
    (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left) (hmono : Mono η.left) :
    let Y := X.baseChangeModel k
    letI : AlgebraicGeometry.IsIntegral Y.toOver.left :=
      GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
    letI : AlgebraicGeometry.IsNoetherian Y.toOver.left := Y.toOver.hom.noetherian_dom
    ∃ (e : TauCeti.Place k L ≃ Y.toSFT.X.PrimeDiv)
      (t : L ≃+* Y.toSFT.X.functionField),
      (∀ R : TauCeti.Place k L, R.degree = Y.toSFT.π.residueDegree (e R).val) ∧
      (∀ (R : TauCeti.Place k L) (x : L), x ≠ 0 → R.ord x = Y.toSFT.X.ord (t x) (e R).val) ∧
      ∀ R, (e R).val =
        (X.rationalPointOfSpec (tensorCentre η hL R)).left (⊥ : PrimeSpectrum k) := by
  let Y := X.baseChangeModel k
  let u := (AlgEquiv.refl : L ≃ₐ[k] L)
  let v := Place.tauCetiEquiv u
  have : IsIntegral Y.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : AlgebraicGeometry.IsNoetherian Y.toOver.left := Y.toOver.hom.noetherian_dom
  let ζ : spec k L ⟶ Y.toOver := tensorGenericPoint (k := k) (L := L) η
  obtain ⟨e, t, hd, ht, hc⟩ := Y.exists_model_places ζ
    (tensorGenericPoint_flat η hflat) (tensorGenericPoint_mono η hmono)
  have ho (R : TauCeti.Place k L) (x : L) : R.ord x = (v.symm R).ord x := by
    change R.ord (u x) = _
    conv_lhs => rw [← v.apply_symm_apply R]
    exact Place.ord_tauCetiEquiv u (v.symm R) x
  refine ⟨v.symm.trans e, t, fun R ↦ ?_, fun R x hx ↦ (ho R x).trans (ht _ _ hx), fun R ↦ ?_⟩
  · refine Eq.trans ?_ (hd (v.symm R))
    conv_lhs => rw [← v.apply_symm_apply R]
    exact Place.degree_tauCetiEquiv u _
  · obtain ⟨l, hl, hr⟩ := tensorCentre_realizes η hL R
    have he (x : L) : x ∈ R.integers ↔ 0 ≤ (v.symm R).ord x := by
      rw [TauCeti.Place.mem_integers_iff_ord_nonneg, ho R]
    refine (hc (v.symm R) R.integers he l hl).trans (hr.trans ?_)
    exact congrArg _ (Subsingleton.elim _ _)

end SectionConjecture.ConstantExtension

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV

/-- Evaluation of a relative morphism commutes with the action on the
coefficient field over its field of definition. -/
theorem map_relativeAbelValue {K E k : Type} [Field K] [Field E] [Field k]
    [Algebra K E] [Algebra K k] [Algebra E k] [IsScalarTower K E k]
    {X : SmoothProjCurve K} (A : SAV.AbVar E) (ψ : X.baseChange E ⟶ A.sch)
    (f : k →ₐ[E] k) (y : spec K k ⟶ X.toOver) :
    A.map f (relativeAbelValue A ψ y) =
      relativeAbelValue A ψ (specMap (f.restrictScalars K) ≫ y) := by
  have e : specMap f ≫ pointOfScalarTower y =
      pointOfScalarTower (E := E) (specMap (f.restrictScalars K) ≫ y) := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [pointOfScalarTower, Over.comp_left, Over.homMk_left,
        baseChangePoint, Category.assoc, pullback.lift_fst]
      rfl
    · exact (Over.w (specMap f ≫ pointOfScalarTower y)).trans (Over.w _).symm
  apply Additive.toMul.injective
  change specMap f ≫ pointOfScalarTower y ≫ ψ = pointOfScalarTower _ ≫ ψ
  rw [← Category.assoc, e]

end SectionConjecture
