import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField
import SectionConjecture.Standard.DVRDomination

/-!
# Specializations through discrete valuation rings

Two ingredients of the valuative criterion of separatedness with discrete valuation rings,
`Standard.isSeparated_of_valuativeCriterion_dvr`:

* `Standard.exists_isDiscreteValuationRing_of_specializes`: in a locally noetherian scheme, a
  specialization `x' ⤳ x` with `x' ≠ x` is the image of the spectrum of a discrete valuation ring,
  its generic point going to `x'` and its closed point to `x` (Stacks, Tag 054F).
* `Standard.comp_fst_eq_comp_snd_of_mem_range_diagonal`: a morphism from the spectrum of a field
  to `X ×_Y X` whose point lies on the diagonal has equal projections.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- **A specialization is the image of a discrete valuation ring.** Let `X` be a locally noetherian
scheme and `x' ⤳ x` a specialization with `x' ≠ x`. Then there are a discrete valuation ring `A`
and a morphism `g : Spec A ⟶ X` sending the closed point to `x` and the generic point, the image of
`Spec (FractionRing A)`, to `x'`. This is the case `x' ≠ x` of The Stacks Project, Tag 054F
(Lemma 28.5.10 (1)).

The prime `𝔭` of `𝒪_{X,x}` given by `x'` is not maximal, so `𝒪_{X,x}/𝔭` is a noetherian local
domain which is not a field, and a discrete valuation ring dominating it
(`Standard.exists_isDiscreteValuationRing_dominates`) gives `g`. -/
theorem exists_isDiscreteValuationRing_of_specializes {X : Scheme.{u}} [IsLocallyNoetherian X]
    {x' x : X} (h : x' ⤳ x) (hne : x' ≠ x) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
      (g : Spec (.of A) ⟶ X), g (closedPoint A) = x ∧
        (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ g)
          (closedPoint (FractionRing A)) = x' := by
  obtain ⟨𝔭, h𝔭⟩ : x' ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact h
  have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
  let R := X.presheaf.stalk x ⧸ 𝔭.asIdeal
  have : IsDomain R := Ideal.Quotient.isDomain _
  have : IsLocalRing R := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hR : ¬IsField R := fun hR ↦ hne <| by
    have h𝔭x : 𝔭 = closedPoint _ := PrimeSpectrum.ext
      (IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _ hR))
    rw [← h𝔭, h𝔭x, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨A, hA, hle, hloc⟩ := exists_isDiscreteValuationRing_dominates R hR (FractionRing R)
  let φ : R →+* A :=
    (algebraMap R (FractionRing R)).codRestrict A.toSubring fun r ↦ hle ⟨r, rfl⟩
  have hφ : Function.Injective φ := fun r s hrs ↦
    IsFractionRing.injective R (FractionRing R) congr(($hrs : FractionRing R))
  have : IsLocalHom φ := @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ hloc
    (.of_surjective _ (algebraMap R (FractionRing R)).rangeRestrict_surjective)
  have : IsLocalHom (Ideal.Quotient.mk 𝔭.asIdeal) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  let ψ : X.presheaf.stalk x ⟶ .of A := CommRingCat.ofHom (φ.comp (Ideal.Quotient.mk _))
  have : IsLocalHom ψ.hom := inferInstanceAs (IsLocalHom (φ.comp (Ideal.Quotient.mk 𝔭.asIdeal)))
  refine ⟨A, inferInstance, inferInstance, hA, Spec.map ψ ≫ X.fromSpecStalk x, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply,
      show Spec.map ψ (closedPoint A) = closedPoint _ from comap_closedPoint ψ.hom]
    exact Scheme.fromSpecStalk_closedPoint
  · simp only [Scheme.Hom.comp_apply]
    rw [← h𝔭]
    congr 1
    apply PrimeSpectrum.ext
    change Ideal.comap ψ.hom (Ideal.comap (algebraMap A (FractionRing A))
      (maximalIdeal (FractionRing A))) = 𝔭.asIdeal
    rw [IsLocalRing.maximalIdeal_eq_bot,
      Ideal.comap_bot_of_injective _ (IsFractionRing.injective A _), ← RingHom.ker_eq_comap_bot]
    exact (RingHom.ker_comp_of_injective _ hφ).trans (Ideal.mk_ker (R := X.presheaf.stalk x))

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- **Points of the diagonal.** Let `f : X ⟶ Y` be a morphism of schemes and `K` a field. A
morphism `t : Spec K ⟶ X ×_Y X` whose point lies in the image of the diagonal has equal
projections: `t ≫ pr₁ = t ≫ pr₂`.

If `t` sends the point to `Δ x`, both composites send it to `x`. Their maps of residue fields
factor through the maps `κ(x) ⟶ κ(Δ x)` of the two projections, which become the identity after
the map `κ(Δ x) ⟶ κ(x)` of the diagonal; that map is injective, so they agree. This is the
argument of Mathlib's `AlgebraicGeometry.tfae_universallyInjective`. -/
theorem comp_fst_eq_comp_snd_of_mem_range_diagonal {X Y : Scheme.{u}} (f : X ⟶ Y) {K : Type u}
    [Field K] (t : Spec (.of K) ⟶ pullback f f)
    (ht : t (closedPoint K) ∈ Set.range (pullback.diagonal f)) :
    t ≫ pullback.fst f f = t ≫ pullback.snd f f := by
  obtain ⟨x, hx⟩ := ht
  apply (X.SpecToEquivOfField K).injective
  rw [Scheme.SpecToEquivOfField_eq_iff]
  have e₁ : (t ≫ pullback.fst f f) (closedPoint K) = x := by
    rw [Scheme.Hom.comp_apply, ← hx, ← Scheme.Hom.comp_apply, pullback.diagonal_fst]
    rfl
  have e₂ : (t ≫ pullback.snd f f) (closedPoint K) = x := by
    rw [Scheme.Hom.comp_apply, ← hx, ← Scheme.Hom.comp_apply, pullback.diagonal_snd]
    rfl
  refine ⟨e₁.trans e₂.symm, ?_⟩
  dsimp
  simp only [Scheme.descResidueField_stalkClosedPointTo_comp, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((pullback f f).residueFieldCongr hx.symm).hom]
  have : Mono (Scheme.Hom.residueFieldMap (pullback.diagonal f) x) :=
    ConcreteCategory.mono_of_injective _ (RingHom.injective _)
  simp [← cancel_mono ((pullback.diagonal f).residueFieldMap x), ← Scheme.residueFieldMap_comp,
    (pullback.fst f f).residueFieldMap_congr', (pullback.snd f f).residueFieldMap_congr'_assoc,
    Scheme.Hom.residueFieldMap_congr (pullback.diagonal_snd f),
    Scheme.Hom.residueFieldMap_congr (pullback.diagonal_fst f)]

end SectionConjecture.Standard
