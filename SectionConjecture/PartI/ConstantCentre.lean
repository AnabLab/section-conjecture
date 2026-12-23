import SectionConjecture.Foundations.ValuativeLift
import SectionConjecture.PartI.ConstantPlace
import SectionConjecture.PartI.DiagonalCentre
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# The centre of a constant point after extending constants

For Lemma 9.3 (`lem:fibre`), a rational point of the original curve supplies the fixed
base point on the base-changed model. Its place is nontrivial on the original function field.
-/

namespace SectionConjecture.ConstantExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
open scoped TensorProduct

noncomputable section

/-- Rational points over a field agree if they have the same image on the underlying scheme. -/
theorem eq_of_same_centre {K : Type} [Field K] {Y : Over (Spec (.of K))}
    {a b : spec K K ⟶ Y} (h : a.left (IsLocalRing.closedPoint K) =
      b.left (IsLocalRing.closedPoint K)) : a = b := by
  let z := a.left (IsLocalRing.closedPoint K)
  let t := Y.left.fromSpecResidueField z
  let r := Spec.map (Y.left.descResidueField (Scheme.stalkClosedPointTo a.left))
  have hr : r ≫ t = a.left :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y.left a.left
  have ha : a.left ≫ Y.hom = 𝟙 (Spec (.of K)) := by simp [SAV.spec]
  have hb : b.left ≫ Y.hom = 𝟙 (Spec (.of K)) := by simp [SAV.spec]
  have hi : IsIso (Y.left.descResidueField (Scheme.stalkClosedPointTo a.left)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (TauCeti.AlgebraicGeometry.descResidueField_bijective_of_section ha)
  have : IsIso r := by dsimp [r]; infer_instance
  have hrt : r ≫ (t ≫ Y.hom) = 𝟙 _ := by rw [← Category.assoc, hr, ha]
  have : IsIso (t ≫ Y.hom) :=
    (isIso_comp_left_iff r _).mp (hrt.symm ▸ inferInstanceAs (IsIso (𝟙 (Spec (.of K)))))
  have hfac (m : Spec (.of K) ⟶ Y.left) (hm : m (IsLocalRing.closedPoint K) = z) :
      ∃ s : Spec (.of K) ⟶ Spec (Y.left.residueField z), s ≫ t = m := by
    change ∃ v : Spec (.of K) ⟶ Spec (Y.left.residueField z),
      v ≫ Y.left.fromSpecResidueField z = m
    rw [← hm]
    exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y.left m⟩
  obtain ⟨s, hs⟩ := hfac b.left h.symm
  have hrs : r = s := by
    apply (cancel_mono (t ≫ Y.hom)).mp
    rw [hrt, ← Category.assoc, hs, hb]
  ext1
  rw [← hr, ← hs, hrs]

private theorem exists_place_lift {K E : Type} [Field K] [Field E] [Algebra K E]
    {Y : Over (Spec (.of K))} [IsProper Y.hom]
    (η : spec K E ⟶ Y) (q : TauCeti.Place K E) :
    ∃ l : spec K q.integers ⟶ Y, specMap (IsScalarTower.toAlgHom K q.integers E) ≫ l = η :=
  SectionConjecture.exists_valuativeLift q.integers η

private theorem exists_rational_place_lift {K E : Type} [Field K] [Field E] [Algebra K E]
    (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (a : spec K K ⟶ X.toOver) :
    ∃ (q : TauCeti.Place K E) (hq : q.degree = 1) (l : spec K q.integers ⟶ X.toOver),
      specMap (IsScalarTower.toAlgHom K q.integers E) ≫ l = η ∧
        specMap (constantResidue q hq) ≫ l = a := by
  let Y := X.toOver.left
  let x := a.left (IsLocalRing.closedPoint K)
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian X.toOver.hom
  have ha : a.left ≫ X.toOver.hom = 𝟙 (Spec (.of K)) := by simp [SAV.spec]
  have hxcl : IsClosed ({x} : Set Y) := TauCeti.AlgebraicGeometry.isClosed_singleton_of_section ha
  have hx : Order.coheight x = 1 := by
    have hle : Order.coheight x ≤ 1 := by
      exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le
    refine le_antisymm hle (Order.one_le_iff_ne_zero.mpr fun hzero ↦ ?_)
    have hs : genericPoint Y ⤳ x := genericPoint_specializes x
    have hxg : x = genericPoint Y :=
      (Specializes.antisymm ((Order.coheight_eq_zero.mp hzero) hs) hs).eq
    have hxy (y : Y) : y = x := by
      have hs : x ⤳ y := by rw [hxg]; exact genericPoint_specializes y
      exact Set.mem_singleton_iff.mp (hs.mem_closed hxcl (Set.mem_singleton x))
    have hdim : topologicalKrullDim Y ≤ 0 := by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
      exact iSup_le fun y ↦ by rw [hxy y, hzero]; exact le_rfl
    change topologicalKrullDim X.toOver.left ≤ 0 at hdim
    rw [X.dim_eq_one] at hdim
    exact (not_le_of_gt zero_lt_one) hdim
  obtain ⟨e, _, hd, _, hc⟩ := X.exists_model_places η hflat hmono
  let p := e.symm (⟨x, hx⟩ : CodimensionOnePoint Y)
  let q := Place.tauCetiEquiv (AlgEquiv.refl : E ≃ₐ[K] E) p
  have he : (e p).val = x := congrArg Subtype.val (e.apply_symm_apply _)
  have hq : q.degree = 1 := by
    change (Place.tauCetiEquiv (AlgEquiv.refl : E ≃ₐ[K] E) p).degree = 1
    rw [Place.degree_tauCetiEquiv (AlgEquiv.refl : E ≃ₐ[K] E) p, hd, he]
    exact TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section ha _
  obtain ⟨l, hl⟩ := exists_place_lift η q
  refine ⟨q, hq, l, hl, eq_of_same_centre ?_⟩
  have hmem (f : E) : f ∈ q.integers ↔ 0 ≤ p.ord f := by
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg]
    exact Iff.of_eq (congrArg (0 ≤ ·) (Place.ord_tauCetiEquiv (AlgEquiv.refl : E ≃ₐ[K] E) p f))
  have hc' := hc p q.integers hmem l.left (congrArg (fun g : spec K E ⟶ X.toOver ↦ g.left) hl)
  let r := constantResidue q hq
  have : IsLocalHom r.toRingHom :=
    IsLocalHom.of_surjective _ fun c ↦ ⟨algebraMap K q.integers c, r.commutes c⟩
  change l.left (Spec.map (CommRingCat.ofHom r.toRingHom) (IsLocalRing.closedPoint K)) = x
  rw [Spec_closedPoint]
  exact hc'.symm.trans he

section Tensor

variable {K A B k : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field k] [Algebra K k]

private theorem tensorToBaseChange_fst {Y : Over (Spec (.of K))} (l : spec K A ⟶ Y) :
    tensorToBaseChange (k := k) l ≫
      pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K k))) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K) (A := k) (B := A)).toRingHom) ≫ l.left := by
  simp only [tensorToBaseChange, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
    SAV.spec, Over.mk_hom, pullbackSymmetry_hom_comp_fst_assoc, pullbackSpecIso_inv_snd_assoc]
  rfl

private theorem tensorToBaseChange_comp {Y : Over (Spec (.of K))} (f : A →ₐ[K] B)
    (l : spec K A ⟶ Y) :
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom) ≫ tensorToBaseChange l =
        tensorToBaseChange (k := k) (specMap f ≫ l) := by
  apply pullback.hom_ext
  · rw [Category.assoc, tensorToBaseChange_fst, tensorToBaseChange_fst]
    rw [Over.comp_left]
    change Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K) (A := k) (B := A)).toRingHom) ≫ l.left =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := K) (A := k) (B := B)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ l.left
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl
  · change _ ≫ ((baseChangeOver K k).obj Y).hom =
      tensorToBaseChange (specMap f ≫ l) ≫ ((baseChangeOver K k).obj Y).hom
    rw [Category.assoc, tensorToBaseChange_over, tensorToBaseChange_over]
    change Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] A))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] B)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun u : CommRingCat.of k ⟶ CommRingCat.of (k ⊗[K] B) ↦ Spec.map u)
      (CommRingCat.hom_ext (RingHom.ext fun c ↦
        (Algebra.TensorProduct.map (AlgHom.id k k) f).commutes c))

end Tensor

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]

private theorem exists_constant_lift [IsAlgClosed k]
    (hL : TauCeti.IsFunctionField k L) {Y : Over (Spec (.of K))}
    (η : spec K E ⟶ Y) (a : spec K K ⟶ Y)
    (q : TauCeti.Place K E) (hq : q.degree = 1) (Q : TauCeti.Place k L)
    (hQ : IsConstantPlace q Q)
    (l : spec K q.integers ⟶ Y) (hl : specMap (IsScalarTower.toAlgHom K q.integers E) ≫ l = η)
    (ha : specMap (constantResidue q hq) ≫ l = a) :
    ∃ m : Spec (.of Q.integers) ⟶ ((baseChangeOver K k).obj Y).left,
      Spec.map (CommRingCat.ofHom (algebraMap Q.integers L)) ≫ m =
        (tensorGenericPoint (k := k) (L := L) η).left ∧
      m (IsLocalRing.closedPoint Q.integers) =
        baseChangePoint (AlgHom.id K k) (specMap (Algebra.ofId K k) ≫ a)
          (IsLocalRing.closedPoint k) := by
  let u := (constantIntegerMap k L q).toRingHom.codRestrict Q.integers.toSubring hQ.mem_integers
  refine ⟨Spec.map (CommRingCat.ofHom u) ≫ tensorToBaseChange l, ?_, ?_⟩
  · rw [← Spec.map_comp_assoc]
    change Spec.map (CommRingCat.ofHom (constantIntegerMap k L q).toRingHom) ≫
      tensorToBaseChange l = Spec.map (CommRingCat.ofHom (algebraMap (k ⊗[K] E) L)) ≫
        tensorToBaseChange η
    change Spec.map (CommRingCat.ofHom ((algebraMap (k ⊗[K] E) L).comp
      (Algebra.TensorProduct.map (AlgHom.id k k)
        (IsScalarTower.toAlgHom K q.integers E)).toRingHom)) ≫ tensorToBaseChange l = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, tensorToBaseChange_comp, hl]
  · let e := Q.residueFieldEquivOfDegreeEqOne (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hL)
    let r : Q.integers →ₐ[k] k :=
      e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k Q.integers Q.ResidueField)
    have hcomp : CommRingCat.ofHom u ≫ CommRingCat.ofHom r.toRingHom =
        CommRingCat.ofHom (constantEval k q hq).toRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      change e.symm (algebraMap Q.integers Q.ResidueField ⟨_, hQ.mem_integers z⟩) =
        constantEval k q hq z
      rw [IsLocalRing.ResidueField.algebraMap_eq, hQ.residue_eq]
      exact e.symm.commutes _
    have hlr : IsLocalHom r.toRingHom :=
      IsLocalHom.of_surjective _ (fun x ↦ ⟨algebraMap k Q.integers x, r.commutes x⟩)
    have heval : Spec.map (CommRingCat.ofHom r.toRingHom) ≫
        Spec.map (CommRingCat.ofHom u) ≫ tensorToBaseChange l =
          baseChangePoint (AlgHom.id K k) (specMap (Algebra.ofId K k) ≫ a) := by
      have ht : Spec.map (CommRingCat.ofHom (constantEval k q hq).toRingHom) ≫
          tensorToBaseChange l =
          baseChangePoint (AlgHom.id K k)
            (specMap ((Algebra.ofId K k).comp (constantResidue q hq)) ≫ l) :=
        tensorToBaseChange_eval l ((Algebra.ofId K k).comp (constantResidue q hq))
      rw [← Spec.map_comp_assoc, hcomp, ht, specMap_comp, Category.assoc, ha]
    have hc := Spec_closedPoint (f := CommRingCat.ofHom r.toRingHom)
    have hv := congrArg (fun g : Spec (.of k) ⟶ ((baseChangeOver K k).obj Y).left ↦
      g (IsLocalRing.closedPoint k)) heval
    change (Spec.map (CommRingCat.ofHom u) ≫ tensorToBaseChange l)
        (Spec.map (CommRingCat.ofHom r.toRingHom) (IsLocalRing.closedPoint k)) = _ at hv
    rwa [hc] at hv

variable [IsFractionRing (k ⊗[K] E) L]

/-- The extension of a rational point of the original curve has a place nontrivial on the
original function field and fixed by every induced automorphism of the constants
(Lemma 9.3, `lem:fibre`). Its local spectrum gives the valuative lift of the generic point. -/
theorem exists_constant_centre_lift [IsAlgClosed k] (hL : TauCeti.IsFunctionField k L)
    (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (a : spec K K ⟶ X.toOver) :
    ∃ (Q : TauCeti.Place k L)
        (m : Spec (.of Q.integers) ⟶ ((baseChangeOver K k).obj X.toOver).left),
      (∃ x : E, 0 < Q.ord (inc (K := K) k L x)) ∧
      (∀ σ : k ≃ₐ[K] k, TauCeti.Place.equivOfRingEquiv σ.toRingEquiv
        (extendConstants (E := E) (L := L) σ) (extendConstants_algebraMap_const σ) Q = Q) ∧
      Spec.map (CommRingCat.ofHom (algebraMap Q.integers L)) ≫ m =
        (tensorGenericPoint (k := k) (L := L) η).left ∧
      m (IsLocalRing.closedPoint Q.integers) =
        baseChangePoint (AlgHom.id K k) (specMap (Algebra.ofId K k) ≫ a)
          (IsLocalRing.closedPoint k) := by
  obtain ⟨q, hq, l, hl, ha⟩ := exists_rational_place_lift X η hflat hmono a
  obtain ⟨Q, hQ⟩ := exists_isConstantPlace hL q hq
  obtain ⟨m, hm, hc⟩ := exists_constant_lift hL η a q hq Q hQ l hl ha
  exact ⟨Q, m, hQ.exists_ord_inc_pos, fun σ ↦
    hQ.equivOfRingEquiv_eq hq σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
      (extendConstants_algebraMap_const σ) (extendConstants_inc σ), hm, hc⟩

end

end SectionConjecture.ConstantExtension
