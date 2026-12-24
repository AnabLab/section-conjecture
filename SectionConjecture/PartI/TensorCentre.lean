import SectionConjecture.Foundations.ValuativeLift
import SectionConjecture.PartI.DiagonalCentre

/-!
# Specialization after a constant extension

The centres of places commute with the action of automorphisms of the constants.
This supports the Abel tests in Lemma 9.3 (`lem:fibre`).
-/

namespace SectionConjecture.ConstantExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open scoped TensorProduct

noncomputable section

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

private def placeResidue [IsAlgClosed k]
    (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L) : R.integers →ₐ[k] k :=
  (R.residueFieldEquivOfDegreeEqOne
    (R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL)).symm.toAlgHom.comp
      (IsScalarTower.toAlgHom k R.integers R.ResidueField)

private theorem placeResidue_surjective [IsAlgClosed k]
    (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L) :
    Function.Surjective (placeResidue hL R) :=
  fun c ↦ ⟨algebraMap k R.integers c, (placeResidue hL R).commutes c⟩

omit [IsFractionRing (k ⊗[K] E) L] in
private theorem exists_tensorLift {X : SmoothProjCurve K} (η : spec K E ⟶ X.toOver)
    (R : TauCeti.Place k L) :
    ∃ l : spec k R.integers ⟶ X.baseChange k,
      specMap (IsScalarTower.toAlgHom k R.integers L) ≫ l = tensorGenericPoint η := by
  have : IsProper (X.baseChange k).hom := (X.baseChangeModel k).proper
  exact SectionConjecture.exists_valuativeLift R.integers (tensorGenericPoint η)

private def tensorLift {X : SmoothProjCurve K} (η : spec K E ⟶ X.toOver)
    (R : TauCeti.Place k L) : spec k R.integers ⟶ X.baseChange k :=
  (exists_tensorLift η R).choose

omit [IsFractionRing (k ⊗[K] E) L] in
private theorem tensorLift_spec {X : SmoothProjCurve K} (η : spec K E ⟶ X.toOver)
    (R : TauCeti.Place k L) :
    specMap (IsScalarTower.toAlgHom k R.integers L) ≫ tensorLift η R = tensorGenericPoint η :=
  (exists_tensorLift η R).choose_spec

omit [IsFractionRing (k ⊗[K] E) L] in
/-- Any lift of the generic point to the valuation ring of a place is the chosen one, since the
base change of the curve is separated. -/
private theorem eq_tensorLift {X : SmoothProjCurve K} (η : spec K E ⟶ X.toOver)
    (R : TauCeti.Place k L) (l : spec k R.integers ⟶ X.baseChange k)
    (hl : specMap (IsScalarTower.toAlgHom k R.integers L) ≫ l = tensorGenericPoint η) :
    l = tensorLift η R := by
  have : IsProper (X.baseChange k).hom := (X.baseChangeModel k).proper
  exact valuativeLift_unique R.integers (hl.trans (tensorLift_spec η R).symm)

omit [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] in
/-- A local `k`-algebra map from the valuation ring of a place to `k` is the residue map. -/
private theorem eq_placeResidue [IsAlgClosed k] (hL : TauCeti.IsFunctionField k L)
    (R : TauCeti.Place k L) (r : R.integers →ₐ[k] k) (hr : IsLocalHom r.toRingHom) :
    r = placeResidue hL R := by
  ext a
  set c := placeResidue hL R a
  have h0 : placeResidue hL R (a - algebraMap k R.integers c) = 0 := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hnu : ¬ IsUnit (a - algebraMap k R.integers c) := fun h ↦
    not_isUnit_zero (h0 ▸ h.map (placeResidue hL R).toRingHom)
  have h1 : r (a - algebraMap k R.integers c) = 0 := by
    by_contra hne
    exact hnu (IsLocalHom.map_nonunit (f := r.toRingHom) _ (isUnit_iff_ne_zero.mpr hne))
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h1
  exact h1

/-- The rational point of the original curve defined by reduction at a place
of the scalar-extended function field over algebraically closed constants. -/
def tensorCentre [IsAlgClosed k] {X : SmoothProjCurve K} (η : spec K E ⟶ X.toOver)
    (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L) : spec K k ⟶ X.toOver :=
  Over.homMk ((specMap (placeResidue hL R)).left ≫ (tensorLift η R).left ≫
    pullback.fst X.toOver.hom (spec K k).hom) (by
      simp only [Category.assoc, pullback.condition]
      have h := (tensorLift η R).w
      change (tensorLift η R).left ≫ pullback.snd X.toOver.hom (spec K k).hom =
        (spec k R.integers).hom at h
      rw [reassoc_of% h, reassoc_of% (specMap (placeResidue hL R)).w]
      have hId : (spec k k).hom = 𝟙 (Spec (.of k)) := by
        simp only [SAV.spec, Over.mk_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      rw [hId]
      exact Category.id_comp (obj := Scheme) (spec K k).hom)

omit [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] in
/-- The valuation ring of a place has a local `k`-algebra map to `k`: the residue map, since the
place has degree one. -/
theorem exists_isLocalHom_residue [IsAlgClosed k] (hL : TauCeti.IsFunctionField k L)
    (R : TauCeti.Place k L) : ∃ r : R.integers →ₐ[k] k, IsLocalHom r.toRingHom :=
  ⟨placeResidue hL R, IsLocalHom.of_surjective _ (placeResidue_surjective hL R)⟩

omit [IsFractionRing (k ⊗[K] E) L] in
/-- **The centre of a place is read off any lift of the generic point**: for a lift
`l : Spec O_R → X_k` of the generic point of `X_k` and a local `k`-algebra map `r : O_R → k`,
the centre of `R` is `Spec k → Spec O_R → X_k → X`. -/
theorem tensorCentre_left_eq [IsAlgClosed k] {X : SmoothProjCurve K} (η : spec K E ⟶ X.toOver)
    (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L)
    (l : spec k R.integers ⟶ X.baseChange k)
    (hl : specMap (IsScalarTower.toAlgHom k R.integers L) ≫ l = tensorGenericPoint η)
    (r : R.integers →ₐ[k] k) (hr : IsLocalHom r.toRingHom) :
    (tensorCentre η hL R).left =
      (specMap r).left ≫ l.left ≫ pullback.fst X.toOver.hom (spec K k).hom := by
  rw [eq_tensorLift η R l hl, eq_placeResidue hL R r hr]
  rfl

omit [IsFractionRing (k ⊗[K] E) L] in
/-- The specialization of the generic point at a place is its chosen rational centre. -/
theorem tensorCentre_realizes [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L) :
    ∃ l : Spec (.of R.integers) ⟶ (X.baseChange k).left,
      Spec.map (CommRingCat.ofHom (algebraMap R.integers L)) ≫ l =
        (tensorGenericPoint (k := k) (L := L) η).left ∧
      l (IsLocalRing.closedPoint R.integers) =
        (X.rationalPointOfSpec (tensorCentre η hL R)).left (IsLocalRing.closedPoint k) := by
  refine ⟨(tensorLift η R).left, congrArg Over.Hom.left (tensorLift_spec η R), ?_⟩
  let r := placeResidue hL R
  let : IsLocalHom r.toRingHom := IsLocalHom.of_surjective _ (placeResidue_surjective hL R)
  have hc := Spec_closedPoint (f := CommRingCat.ofHom r.toRingHom)
  have he : (specMap r).left ≫ (tensorLift η R).left =
      (X.rationalPointOfSpec (tensorCentre η hL R)).left := by
    apply pullback.hom_ext
    · rw [SmoothProjCurve.rationalPointOfSpec_left, baseChangePoint, pullback.lift_fst]
      rfl
    · have h := (tensorLift η R).w
      change (tensorLift η R).left ≫ pullback.snd X.toOver.hom (spec K k).hom =
        (spec k R.integers).hom at h
      change ((specMap r).left ≫ (tensorLift η R).left) ≫
        pullback.snd X.toOver.hom (spec K k).hom = _
      rw [Category.assoc, h, (specMap r).w, SmoothProjCurve.rationalPointOfSpec_left,
        baseChangePoint, pullback.lift_snd, specMap_id, Over.id_left]
      simp only [SAV.spec, Over.mk_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id,
        Spec.map_id, Over.mk_left]
  rw [← he]
  exact (congrArg (fun t ↦ (tensorLift η R).left t) hc).symm

omit [IsFractionRing (k ⊗[K] E) L] in
private theorem tensorGenericPoint_fst {X : SmoothProjCurve K} (η : spec K E ⟶ X.toOver) :
    (tensorGenericPoint (k := k) (L := L) η).left ≫ pullback.fst X.toOver.hom (spec K k).hom =
      Spec.map (CommRingCat.ofHom (inc (K := K) k L)) ≫ η.left := by
  change (tensorGenericPoint (k := k) (L := L) η).left ≫
    pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K k))) = _
  simp only [tensorGenericPoint, Over.homMk_left, tensorToBaseChange, Over.pullback_map_left,
    Category.assoc, pullback.lift_fst, SAV.spec, Over.mk_hom, pullbackSymmetry_hom_comp_fst_assoc,
    pullbackSpecIso_inv_snd_assoc]
  rw [← Spec.map_comp_assoc]
  rfl

omit [IsFractionRing (k ⊗[K] E) L] in
/-- The generic point of `X_k`, projected to `X`, is `Spec L → Spec E → X` along the inclusion
`E → L`. -/
theorem tensorGenericPoint_left_fst {X : SmoothProjCurve K} (η : spec K E ⟶ X.toOver) :
    (tensorGenericPoint (k := k) (L := L) η).left ≫ pullback.fst X.toOver.hom (spec K k).hom =
      Spec.map (CommRingCat.ofHom (inc (K := K) k L)) ≫ η.left :=
  tensorGenericPoint_fst η

private theorem valuationRing_transport [IsAlgClosed k]
    (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L)
    (σ : k ≃ₐ[K] k) (τ : L ≃+* L)
    (hτ : ∀ a : k, τ (algebraMap k L a) = algebraMap k L (σ a)) :
    let R' := TauCeti.Place.equivOfRingEquiv σ.toRingEquiv τ hτ R
    ∃ e : R.integers ≃+* R'.integers,
      (∀ a, (e a : L) = τ a) ∧
      (placeResidue hL R').toRingHom.comp e.toRingHom =
        σ.toRingHom.comp (placeResidue hL R).toRingHom := by
  intro R'
  have hm (x : L) : x ∈ R.integers ↔ τ x ∈ R'.integers := by
    rw [TauCeti.Place.mem_integers_iff, TauCeti.Place.mem_integers_iff]
    change R.valuation x ≤ 1 ↔ (TauCeti.Place.equivOfRingEquiv σ.toRingEquiv τ hτ R).valuation (τ x) ≤ 1
    rw [TauCeti.Place.valuation_equivOfRingEquiv, τ.symm_apply_apply]
  let e := τ.restrict R.integers R'.integers hm
  have he (a : R.integers) : (e a : L) = τ a := rfl
  refine ⟨e, he, ?_⟩
  have hker (a : R.integers) (ha : placeResidue hL R a = 0) : placeResidue hL R' (e a) = 0 := by
    let r := placeResidue hL R
    let r' := placeResidue hL R'
    let : IsLocalHom r.toRingHom := IsLocalHom.of_surjective _ (placeResidue_surjective hL R)
    let : IsLocalHom r'.toRingHom := IsLocalHom.of_surjective _ (placeResidue_surjective hL R')
    let : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm.toRingHom e.left_inv
    have hnu : ¬ IsUnit a := fun h ↦ not_isUnit_zero ((ha ▸ h.map r.toRingHom))
    have hnu' : ¬ IsUnit (e a) := fun h ↦ hnu (IsLocalHom.map_nonunit (f := e.toRingHom) a h)
    by_contra hn
    exact hnu' (IsLocalHom.map_nonunit (f := r'.toRingHom) _ (isUnit_iff_ne_zero.mpr hn))
  ext a
  change placeResidue hL R' (e a) = σ (placeResidue hL R a)
  set c := placeResidue hL R a
  have hc : e (algebraMap k R.integers c) = algebraMap k R'.integers (σ c) := Subtype.ext (hτ c)
  have h := hker (a - algebraMap k R.integers c) (by rw [map_sub, (placeResidue hL R).commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
  rw [map_sub, hc, map_sub, (placeResidue hL R').commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_eq_zero] at h
  exact h

/-- Moving a place by an automorphism of the constants acts on its rational centre
by that field automorphism. -/
theorem tensorCentre_transport [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L)
    (σ : k ≃ₐ[K] k) (R : TauCeti.Place k L) :
    let τ := extendConstants (E := E) (L := L) σ
    let R' := TauCeti.Place.equivOfRingEquiv σ.toRingEquiv τ (extendConstants_algebraMap_const σ) R
    tensorCentre η hL R' = specMap σ.toAlgHom ≫ tensorCentre η hL R := by
  intro τ R'
  obtain ⟨e, he, hr⟩ := valuationRing_transport hL R σ τ (extendConstants_algebraMap_const σ)
  let l := (tensorLift η R).left ≫ pullback.fst X.toOver.hom (spec K k).hom
  let l' := (tensorLift η R').left ≫ pullback.fst X.toOver.hom (spec K k).hom
  let i := CommRingCat.ofHom (algebraMap R.integers L)
  let i' := CommRingCat.ofHom (algebraMap R'.integers L)
  let t := CommRingCat.ofHom τ.toRingHom
  let u := CommRingCat.ofHom e.toRingHom
  have hi : u ≫ i' = i ≫ t := CommRingCat.hom_ext (RingHom.ext he)
  have hl : Spec.map i ≫ l = Spec.map (CommRingCat.ofHom (inc k L)) ≫ η.left :=
    (Category.assoc _ _ _).symm.trans <| (congrArg
      (fun f ↦ f ≫ pullback.fst X.toOver.hom (spec K k).hom)
      (congrArg Over.Hom.left (tensorLift_spec η R))).trans (tensorGenericPoint_fst η)
  have hl' : Spec.map i' ≫ l' = Spec.map (CommRingCat.ofHom (inc k L)) ≫ η.left :=
    (Category.assoc _ _ _).symm.trans <| (congrArg
      (fun f ↦ f ≫ pullback.fst X.toOver.hom (spec K k).hom)
      (congrArg Over.Hom.left (tensorLift_spec η R'))).trans (tensorGenericPoint_fst η)
  have hsep : X.toOver.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from X.toOver.hom]
    infer_instance⟩
  have hi' : IsDominant (Spec.map i') := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap R'.integers L)).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R'.integers L)]
    exact bot_le
  have hl_eq : Spec.map u ≫ l = l' := by
    apply ext_of_isDominant (Spec.map i')
    rw [← Spec.map_comp_assoc, hi, Spec.map_comp_assoc, hl, hl', ← Spec.map_comp_assoc]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext (extendConstants_inc σ))
  ext1
  change Spec.map (CommRingCat.ofHom (placeResidue hL R').toRingHom) ≫ l' =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (placeResidue hL R).toRingHom) ≫ l
  rw [← hl_eq, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  apply congrArg (fun f ↦ Spec.map f ≫ l)
  exact CommRingCat.hom_ext hr

end
end SectionConjecture.ConstantExtension
