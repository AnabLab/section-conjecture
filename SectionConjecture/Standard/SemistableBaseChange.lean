import SectionConjecture.Standard.CompactTypeAction
import SectionConjecture.Standard.SturdyModel

/-!
# Base change of a semistable normal model

The geometric special fibres are identified by pasting pullbacks. The base-changed total
space is normal by the integral normal generic fibre and reduced special fibre criterion.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open OAI.NumericalDimensionOne (StalkwiseNormal)
open SectionConjecture.SmoothProjCurve.GoodModel
  (comapRingHom genericFibreBaseChangeIso)

namespace SectionConjecture.SmoothProjCurve.NormalModel

private def quotientMapPow {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (n : ℕ) :
    R ⧸ (maximalIdeal R) ^ n →+* S ⧸ (maximalIdeal S) ^ n :=
  Ideal.quotientMap _ f (by
    rw [← maximalIdeal_comap f]
    exact Ideal.le_comap_pow f n)

private def completionComponent {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (n : ℕ) :
    AdicCompletion (maximalIdeal R) R →+* S ⧸ (maximalIdeal S) ^ n :=
  (quotientMapPow f n).comp (AdicCompletion.evalₐ (maximalIdeal R) n).toRingHom

private theorem completionComponent_compatible {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal S) hmn).comp (completionComponent f n) =
      completionComponent f m := by
  apply RingHom.ext
  intro x
  let I := maximalIdeal R
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.eval I R n x)
  have he := AdicCompletion.transitionMap_comp_eval_apply I R hmn x
  change AdicCompletion.transitionMap I R hmn (AdicCompletion.eval I R n x) =
    AdicCompletion.eval I R m x at he
  rw [← hr] at he
  change Ideal.Quotient.mk (I ^ m • ⊤ : Ideal R) r = AdicCompletion.eval I R m x at he
  have hn : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) r := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), ← hr]
    rfl
  have hm : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) r := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), ← he]
    rfl
  change Ideal.Quotient.factorPow _ hmn (quotientMapPow f n (AdicCompletion.evalₐ I n x)) =
    quotientMapPow f m (AdicCompletion.evalₐ I m x)
  rw [hn, hm]
  rfl

private def completionMap {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    AdicCompletion (maximalIdeal R) R →+* AdicCompletion (maximalIdeal S) S :=
  AdicCompletion.liftRingHom _ (completionComponent f) (completionComponent_compatible f)

private theorem completionMap_apply_eval {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    (x : AdicCompletion (maximalIdeal R) R) (n : ℕ) :
    AdicCompletion.evalₐ (maximalIdeal S) n (completionMap f x) =
      quotientMapPow f n (AdicCompletion.evalₐ (maximalIdeal R) n x) :=
  AdicCompletion.evalₐ_liftRingHom _ (completionComponent f) (completionComponent_compatible f) n x

private theorem completionMap_left_inv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    [IsLocalHom f] [IsLocalHom g] (h : Function.LeftInverse g f)
    (x : AdicCompletion (maximalIdeal R) R) :
    completionMap g (completionMap f x) = x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [completionMap_apply_eval, completionMap_apply_eval]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  rw [← hr]
  exact congrArg (Ideal.Quotient.mk ((maximalIdeal R) ^ n)) (h r)

private def completionEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    AdicCompletion (maximalIdeal R) R ≃+* AdicCompletion (maximalIdeal S) S := by
  let : IsLocalHom e.toRingHom := ⟨fun a ha => by simpa using ha.map e.symm⟩
  let : IsLocalHom e.symm.toRingHom := ⟨fun a ha => by simpa using ha.map e⟩
  exact
    { __ := completionMap e.toRingHom
      invFun := completionMap e.symm.toRingHom
      left_inv := completionMap_left_inv e.toRingHom e.symm.toRingHom e.symm_apply_apply
      right_inv := completionMap_left_inv e.symm.toRingHom e.toRingHom e.apply_symm_apply }

private theorem ker_comp_toMap {K L : Type} [Field K] [Field L] [Algebra K L]
    {O : ValuationSubring K} {O' : ValuationSubring L}
    (hO' : O'.comap (algebraMap K L) = O) {κ : Type} [Field κ] (φ : O' →+* κ)
    (hφ : RingHom.ker φ = maximalIdeal O') :
    RingHom.ker (φ.comp (FundamentalInequality.toMap hO')) = maximalIdeal O := by
  let := FundamentalInequality.isLocalHom_toMap hO'
  change (RingHom.ker φ).comap _ = _
  rw [hφ, maximalIdeal_comap]

/-- A semistable normal model remains semistable
after extending the constants to a discrete valuation ring lying over the original ring
(Pop–Stix, *Arithmetic in the fundamental group of a p-adic curve*, §5.2). -/
theorem exists_semistable_baseChange {K : Type} [Field K] [CharZero K]
    {X : SmoothProjCurve K} {O : ValuationSubring K} (𝒳 : X.NormalModel O)
    (h : 𝒳.IsSemistable) {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L}
    [IsDiscreteValuationRing O'] (hO' : O'.comap (algebraMap K L) = O) :
    ∃ 𝒴 : (X.baseChangeCurve L).NormalModel O', 𝒴.IsSemistable := by
  let f := FundamentalInequality.toMap hO'
  let g := Spec.map (CommRingCat.ofHom f)
  let Y := (Over.pullback g).obj 𝒳.sch
  have : Flat Y.hom := inferInstanceAs (Flat (pullback.snd 𝒳.sch.hom g))
  let C := X.baseChangeCurve L
  let eL : pullback Y.hom (Spec.map (CommRingCat.ofHom (algebraMap O' L))) ≅ C.toOver.left :=
    (Over.forget _).mapIso (genericFibreBaseChangeIso (algebraMap K L) hO' 𝒳.sch ≪≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso 𝒳.generic)
  have := C.geometricallyIntegral
  have : IsIntegral C.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton C.toOver.hom
  have : StalkwiseNormal C.toOver.left := ⟨SmoothProjCurve.isIntegrallyClosed_stalk C⟩
  let eκ {κ : Type} [Field κ] (φ : O' →+* κ) :
      pullback Y.hom (Spec.map (CommRingCat.ofHom φ)) ≅ (𝒳.fibre (φ.comp f)).X :=
    pullbackLeftPullbackSndIso 𝒳.sch.hom g _ ≪≫
      pullback.congrHom rfl (by rw [← Spec.map_comp]; rfl)
  let ρ := residue O'
  have : IsReduced (𝒳.fibre (ρ.comp f)).X :=
    h.isReduced_fibre (ρ.comp f) (ker_comp_toMap hO' ρ ker_residue)
  have hnormal := isIntegral_stalkwiseNormal_of_flat_of_isReduced L Y.hom
    (IsIntegral.of_isIso eL.inv) (stalkwiseNormal_of_isOpenImmersion eL.hom)
    (isReduced_of_isOpenImmersion (eκ ρ).hom)
  let 𝒴 := 𝒳.baseChange hO' hnormal
  refine ⟨𝒴, fun κ _ _ φ hφ x hx => ?_⟩
  let e : (𝒴.fibre φ).X ≅ (𝒳.fibre (φ.comp f)).X := eκ φ
  have hy : IsClosed {e.hom x} := by
    simpa only [Set.image_singleton] using e.hom.isClosedEmbedding.isClosedMap {x} hx
  let E := completionEquiv (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv.symm
  rcases h κ (φ.comp f) (ker_comp_toMap hO' φ hφ) (e.hom x) hy with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩
  · exact Or.inl ⟨E.trans a⟩
  · exact Or.inr ⟨E.trans a⟩

end SectionConjecture.SmoothProjCurve.NormalModel
