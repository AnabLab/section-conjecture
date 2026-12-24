import OAI.NumberTheory.ShaAV.Statement.AbVar
import SectionConjecture.Curves.TauCetiPlaces
import SectionConjecture.Foundations.Jacobian
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
import TauCeti.Topology.KrullDimension

/-!
# Places on a smooth proper model

For the divisor comparison in the last sentence of Draft Corollary 9.4 (`cor:full`),
we identify the given field with the function field of the model. The corresponding
codimension-one point of each place is the centre of every extension of the generic map
over its valuation ring.
-/

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [Y.Over (Spec (.of K))]

/-- A flat monomorphism from a field into an integral scheme identifies its source
with the spectrum of the local ring at the generic point. -/
theorem exists_stalk_spec_map {N : Type} [Field N] {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (η : Spec (.of N) ⟶ Y) [Flat η] [Mono η] :
    ∃ u : Y.presheaf.stalk (genericPoint Y) ⟶ CommRingCat.of N, IsIso (Spec.map u) ∧
      Spec.map u ≫ Y.fromSpecStalk (genericPoint Y) = η := by
  have hη : η (IsLocalRing.closedPoint N) = genericPoint Y := by
    obtain ⟨s, _, hs⟩ := Flat.generalizingMap η
      (genericPoint_specializes (η (IsLocalRing.closedPoint N)))
    exact (congrArg η (Subsingleton.elim _ s)).trans hs
  have hfac : ∃ u : Y.presheaf.stalk (η (IsLocalRing.closedPoint N)) ⟶ CommRingCat.of N,
      Spec.map u ≫ Y.fromSpecStalk (η (IsLocalRing.closedPoint N)) = η :=
    ⟨Scheme.stalkClosedPointTo η, Scheme.Spec_stalkClosedPointTo_fromSpecStalk η⟩
  rw [hη] at hfac
  obtain ⟨u, hu⟩ := hfac
  have : Mono (Spec.map u) := mono_of_mono_fac hu
  have : Surjective (Spec.map u) := ⟨Function.surjective_to_subsingleton _⟩
  exact ⟨u, Flat.isIso_of_surjective_of_mono (Spec.map u), hu⟩

-- The flat monomorphism presents the generic point with its full function field.
private theorem exists_genericEquiv (η : Spec (.of F) ⟶ Y) [Flat η] [Mono η]
    (hK : η ≫ (Y ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K F))) :
    ∃ t : F ≃ₐ[K] Y.functionField,
      Spec.map (CommRingCat.ofHom (t.symm : Y.functionField →+* F)) ≫
        Y.fromSpecStalk (genericPoint Y) = η := by
  obtain ⟨u, h, hu⟩ := exists_stalk_spec_map η
  have hbij := isIso_SpecMap_iff.mp h
  have hbase : CommRingCat.ofHom (algebraMap K Y.functionField) ≫ u =
      CommRingCat.ofHom (algebraMap K F) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← Y.fromSpecStalk_genericPoint_comp_over (k := K),
      ← Category.assoc, hu, hK]
  let s : Y.functionField ≃ₐ[K] F :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective u.hom hbij)
      fun c => congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of F => f c) hbase
  exact ⟨s.symm, hu⟩

-- Identify the local spectrum at x with Spec V and compare the two extensions on Spec F.
private theorem exists_stalk_equiv [Y.IsSeparated] (t : F ≃ₐ[K] Y.functionField)
    (P : Place K F) (x : Y) [IsDiscreteValuationRing (Y.presheaf.stalk x)]
    (hx : Y.toPlace (k := K) x = Place.tauCetiEquiv t P)
    (V : ValuationSubring F) (hV : ∀ f : F, f ∈ V ↔ 0 ≤ P.ord f)
    (l : Spec (.of V) ⟶ Y)
    (hl : Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫ l =
      Spec.map (CommRingCat.ofHom (t.symm : Y.functionField →+* F)) ≫
        Y.fromSpecStalk (genericPoint Y)) :
    ∃ g : Y.presheaf.stalk x ≃+* V,
      (∀ a, (g a : F) = t.symm (algebraMap (Y.presheaf.stalk x) Y.functionField a)) ∧
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Y.fromSpecStalk x = l := by
  have hmem (f : F) : f ∈ V ↔ t f ∈ (Y.toPlace (k := K) x).integers := by
    rw [hx, TauCeti.Place.mem_integers_iff_ord_nonneg, Place.ord_tauCetiEquiv, hV]
  let g : Y.presheaf.stalk x ≃+* V :=
    (Y.stalkToPlaceIntegersAlgEquiv (k := K) x).toRingEquiv.trans
      (t.toRingEquiv.restrict V _ hmem).symm
  have hg : CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (algebraMap V F) =
      CommRingCat.ofHom (algebraMap (Y.presheaf.stalk x) Y.functionField) ≫
        CommRingCat.ofHom (t.symm : Y.functionField →+* F) := by
    ext a
    exact congrArg t.symm (Y.coe_stalkToPlaceIntegersAlgEquiv (k := K) x a)
  have hgen : Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk x) Y.functionField)) ≫
      Y.fromSpecStalk x = Y.fromSpecStalk (genericPoint Y) :=
    Y.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec Y).specializes trivial)
  have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap V F))) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap V F)).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap V F)).mp (IsFractionRing.injective V F)]
    exact bot_le
  have hext : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Y.fromSpecStalk x = l := by
    apply ext_of_isDominant (Spec.map (CommRingCat.ofHom (algebraMap V F)))
    rw [← Spec.map_comp_assoc, hg, Spec.map_comp_assoc, hgen, hl]
  exact ⟨g, fun a ↦ congrArg t.symm (Y.coe_stalkToPlaceIntegersAlgEquiv (k := K) x a), hext⟩

private theorem centre_eq [Y.IsSeparated] (t : F ≃ₐ[K] Y.functionField) (P : Place K F)
    (x : Y) [IsDiscreteValuationRing (Y.presheaf.stalk x)]
    (hx : Y.toPlace (k := K) x = Place.tauCetiEquiv t P)
    (V : ValuationSubring F) (hV : ∀ f : F, f ∈ V ↔ 0 ≤ P.ord f)
    (l : Spec (.of V) ⟶ Y)
    (hl : Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫ l =
      Spec.map (CommRingCat.ofHom (t.symm : Y.functionField →+* F)) ≫
        Y.fromSpecStalk (genericPoint Y)) :
    x = l (IsLocalRing.closedPoint V) := by
  obtain ⟨g, -, hext⟩ := exists_stalk_equiv t P x hx V hV l hl
  have : IsLocalHom g.toRingHom := isLocalHom_of_leftInverse g.symm.toRingHom g.left_inv
  rw [← hext]
  have hp := Spec_closedPoint (f := CommRingCat.ofHom g.toRingHom)
  exact ((congrArg (Y.fromSpecStalk x) hp).trans Scheme.fromSpecStalk_closedPoint).symm

/-- For the divisor comparison in Draft Corollary 9.4 (`cor:full`), the flat monomorphism
identifies places with codimension-one points of the given model, preserving residue degrees
and orders. Every extension over the valuation ring has the corresponding point as centre. -/
theorem exists_model_places (X : SmoothProjCurve K) [AlgebraicGeometry.IsIntegral X.toOver.left]
    [IsLocallyNoetherian X.toOver.left] (η : SAV.spec K F ⟶ X.toOver)
    (hflat : Flat η.left) (hmono : Mono η.left) :
    ∃ (e : Place K F ≃ CodimensionOnePoint X.toOver.left) (t : F ≃+* X.toOver.left.functionField),
      (∀ P : Place K F, P.degree = X.toOver.hom.residueDegree (e P).val) ∧
      (∀ (P : Place K F) (f : F), f ≠ 0 → P.ord f = X.toOver.left.ord (t f) (e P).val) ∧
      ∀ (P : Place K F) (V : ValuationSubring F), (∀ f : F, f ∈ V ↔ 0 ≤ P.ord f) →
        ∀ l : Spec (.of V) ⟶ X.toOver.left,
          Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫ l = η.left →
            (e P).val = l (IsLocalRing.closedPoint V) := by
  let : X.toOver.left.Over (Spec (.of K)) := ⟨X.toOver.hom⟩
  obtain ⟨t, ht⟩ := exists_genericEquiv (K := K) (F := F) (Y := X.toOver.left) η.left η.w
  have : ∀ x : X.toOver.left, IsRegularLocalRing (X.toOver.left.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth X.toOver.hom
  have : X.toOver.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from X.toOver.hom]
    infer_instance⟩
  have hex : ValuativeCriterion.Existence (X.toOver.left ↘ Spec (.of K)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed X.toOver.hom)).1
  have hdim (x : X.toOver.left) : Order.coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le
  let e := (Place.tauCetiEquiv t).trans (CodimensionOnePoint.equivPlace hex hdim).symm
  have he (P : Place K F) :
      X.toOver.left.toPlace (k := K) (e P).val = Place.tauCetiEquiv t P := by
    rw [← CodimensionOnePoint.equivPlace_apply hex hdim]
    exact Equiv.apply_symm_apply _ _
  refine ⟨e, t.toRingEquiv, ?_, ?_, ?_⟩
  · intro P
    rw [← Place.degree_tauCetiEquiv t P, ← he P, Scheme.toPlace_degree_eq_residueDegree]
    rfl
  · intro P f _
    rw [← Place.ord_tauCetiEquiv t P f, ← he P, CodimensionOnePoint.toPlace_ord]
    rfl
  · intro P V hV l hl
    exact centre_eq t P (e P).val (he P) V hV l (hl.trans ht.symm)

/-- The generic map of the model is the function field of its generic point, and every
extension of it over the valuation ring of a place is the stalk at the corresponding
codimension-one point, identified with that valuation ring inside the function field. This is
the evaluation of functions at a point of the curve used in draft §8, `lem:graph`. -/
theorem exists_model_stalks (X : SmoothProjCurve K) [AlgebraicGeometry.IsIntegral X.toOver.left]
    [IsLocallyNoetherian X.toOver.left] (η : SAV.spec K F ⟶ X.toOver)
    (hflat : Flat η.left) (hmono : Mono η.left) :
    ∃ (e : Place K F ≃ CodimensionOnePoint X.toOver.left)
      (t : F ≃+* X.toOver.left.functionField),
      Spec.map (CommRingCat.ofHom t.symm.toRingHom) ≫
          X.toOver.left.fromSpecStalk (genericPoint X.toOver.left) = η.left ∧
      ∀ (P : Place K F) (V : ValuationSubring F), (∀ f : F, f ∈ V ↔ 0 ≤ P.ord f) →
        ∀ l : Spec (.of V) ⟶ X.toOver.left,
          Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫ l = η.left →
            ∃ g : X.toOver.left.presheaf.stalk (e P).val ≃+* V,
              (∀ a, (g a : F) =
                t.symm (algebraMap _ X.toOver.left.functionField a)) ∧
              Spec.map (CommRingCat.ofHom g.toRingHom) ≫
                X.toOver.left.fromSpecStalk (e P).val = l := by
  let : X.toOver.left.Over (Spec (.of K)) := ⟨X.toOver.hom⟩
  obtain ⟨t, ht⟩ := exists_genericEquiv (K := K) (F := F) (Y := X.toOver.left) η.left η.w
  have : ∀ x : X.toOver.left, IsRegularLocalRing (X.toOver.left.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth X.toOver.hom
  have : X.toOver.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from X.toOver.hom]
    infer_instance⟩
  have hex : ValuativeCriterion.Existence (X.toOver.left ↘ Spec (.of K)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed X.toOver.hom)).1
  have hdim (x : X.toOver.left) : Order.coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le
  let e := (Place.tauCetiEquiv t).trans (CodimensionOnePoint.equivPlace hex hdim).symm
  have he (P : Place K F) :
      X.toOver.left.toPlace (k := K) (e P).val = Place.tauCetiEquiv t P := by
    rw [← CodimensionOnePoint.equivPlace_apply hex hdim]
    exact Equiv.apply_symm_apply _ _
  exact ⟨e, t.toRingEquiv, ht, fun P V hV l hl ↦
    exists_stalk_equiv t P (e P).val (he P) V hV l (hl.trans ht.symm)⟩

end SectionConjecture.SmoothProjCurve
