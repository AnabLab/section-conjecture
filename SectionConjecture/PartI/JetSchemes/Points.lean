import SectionConjecture.PartI.JetSchemes.Cover
import SectionConjecture.PartI.JetSchemes.Splitting
import SectionConjecture.Foundations.ValuativeLift

/-!
# Finite covers cannot provide compatible lifts over the relative Witt rings
-/

open AlgebraicGeometry CategoryTheory
namespace SectionConjecture.LocalCover

variable {k K : Type} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime]
  {X Y : Over (Spec (.of k))} (f : Y ⟶ X)

open RelWitt

/-- A lifting of points of X to relative Witt vectors modulo p, given a point
of Y over a coefficient extension and compatible with a change of both rings. -/
def HasRelLifts : Prop :=
  ∃ v : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [CharP S p]
    (i : R →ₐ[k] S) (x : SAV.spec k R ⟶ X) (b : SAV.spec k S ⟶ Y),
    b ≫ f = SAV.specMap i ≫ x → (Spec (.of (modP p i.toRingHom)) ⟶ X.left),
    (∀ {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      [CharP S p] [CharP R p] (i : R →ₐ[k] S) (x : SAV.spec k R ⟶ X)
      (b : SAV.spec k S ⟶ Y) (hb : b ≫ f = SAV.specMap i ≫ x),
      Spec.map (CommRingCat.ofHom (red p i.toRingHom)) ≫ v i x b hb = x.left) ∧
    ∀ {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
      [Algebra k R] [Algebra k S] [Algebra k T] [Algebra k U] [CharP S p] [CharP U p]
      (i : R →ₐ[k] S) (x : SAV.spec k R ⟶ X) (b : SAV.spec k S ⟶ Y)
      (hb : b ≫ f = SAV.specMap i ≫ x)
      (j : T →ₐ[k] U) (y : SAV.spec k T ⟶ X) (c : SAV.spec k U ⟶ Y)
      (hc : c ≫ f = SAV.specMap j ≫ y) (a : R →ₐ[k] T) (d : S →ₐ[k] U)
      (h : d.toRingHom.comp i.toRingHom = j.toRingHom.comp a.toRingHom),
      SAV.specMap a ≫ x = y → SAV.specMap d ≫ b = c →
      Spec.map (CommRingCat.ofHom (mapMod p i.toRingHom j.toRingHom
        a.toRingHom d.toRingHom h)) ≫ v i x b hb = v j y c hc

variable [IsAlgClosed k] [CharP k p]

/-- At the generic point and each valuation ring, a lift over the given finite
cover would give a compatible splitting of the relative Witt ring. -/
theorem no_rel_lifts [IsFinite f.left] [Surjective f.left] (C : SmoothProjCurve k)
    (η : SAV.spec k K ⟶ C.toOver) (heq : C.toOver = X)
    (hflat : Flat η.left) (hmono : Mono η.left)
    (hK : TauCeti.IsFunctionField k K) (hg : 2 ≤ TauCeti.genus k K) :
    ¬ HasRelLifts p f := by
  subst X
  rintro ⟨v, hv, hnat⟩
  have : IsIntegral C.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton C.toOver.hom
  have : IsLocallyNoetherian C.toOver.left := LocallyOfFiniteType.isLocallyNoetherian C.toOver.hom
  obtain ⟨e, t, ht, he⟩ := C.exists_model_stalks η hflat hmono
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p

  obtain ⟨L, _, _, j, b, hj, hb⟩ := exists_lift_of_finite_surjective f η
  let : Algebra K L := j.toRingHom.toAlgebra
  have : FiniteDimensional K L := hj
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have := modP_local p j.toRingHom
  have := red_local p j.toRingHom
  obtain ⟨s, hs, hvη⟩ := exists_split_of_stalk (red p j.toRingHom) _ t.symm η.left ht
    (v j η b hb) (hv j η b hb)
  apply no_integral_section (L := L) p hK hg s hs
  intro P
  let R := P.integers
  let i := IsScalarTower.toAlgHom k R K
  obtain ⟨l, hl⟩ := exists_valuativeLift R η
  have hl' : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ l.left = η.left :=
    congrArg Over.Hom.left hl
  let u := Place.tauCetiEquiv (AlgEquiv.refl : K ≃ₐ[k] K)
  have heq (a : K) : a ∈ R ↔ 0 ≤ (u.symm P).ord a := by
    change a ∈ P.integers ↔ _
    rw [P.mem_integers_iff_ord_nonneg]
    have h := Place.ord_tauCetiEquiv (AlgEquiv.refl : K ≃ₐ[k] K) (u.symm P) a
    change (u (u.symm P)).ord a = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [h]
  obtain ⟨g, -, hg⟩ := he (u.symm P) R heq l.left hl'

  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have hbj : b ≫ f = SAV.specMap (j.comp i) ≫ l := by
    rw [hb, SAV.specMap_comp, Category.assoc, hl]
  obtain ⟨B, _, _, u, d, c, hu, hd, hc, hdc⟩ := exists_integral_model_of_lift f l (j.comp i) b hbj
  have : Nontrivial B := ⟨0, 1, fun h ↦ zero_ne_one (α := L) (by simpa using congrArg d h)⟩
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have := modP_local p u.toRingHom
  have := red_local p u.toRingHom
  obtain ⟨r, -, hvl⟩ := exists_split_of_stalk (red p u.toRingHom) _ g l.left hg
    (v u l c hc) (hv u l c hc)
  have : Mono l.left := by
    rw [← hg]
    have : IsIso (CommRingCat.ofHom g.toRingHom) := inferInstanceAs (IsIso g.toCommRingCatIso.hom)
    infer_instance

  have H : d.toRingHom.comp u.toRingHom = j.toRingHom.comp i.toRingHom :=
    congrArg AlgHom.toRingHom hd
  let m := mapMod p u.toRingHom j.toRingHom i.toRingHom d.toRingHom H
  have hcomp : CommRingCat.ofHom r ≫ CommRingCat.ofHom m =
      CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom s := by
    apply Spec.map_injective
    apply (cancel_mono l.left).mp
    rw [Spec.map_comp, Category.assoc, hvl, Spec.map_comp, Category.assoc, hl', hvη]
    exact hnat u l c hc j η b hb i d H hl hdc
  obtain ⟨a, -, ha⟩ := P.exists_ne_zero_ord_eq 1
  let a' : R := ⟨a, P.mem_integers_iff_ord_nonneg.mpr (by rw [ha]; decide)⟩

  obtain ⟨w, hw⟩ := mk_surjective p u.toRingHom (r a')
  refine ⟨a, ha, RelWitt.map p u.toRingHom j.toRingHom i.toRingHom d.toRingHom H w, ?_, ?_⟩
  · change m (mk p u.toRingHom w) = s a
    rw [hw]
    exact congrArg (fun z ↦ CommRingCat.Hom.hom z a') hcomp
  · change LogDifferential.PlaceIntegral P ((truncatedWittMap p d.toRingHom
      (snd p u.toRingHom w)).coeff 1)
    rw [truncatedWittMap_coeff]
    have h := (hu.to_isIntegral ((snd p u.toRingHom w).coeff 1)).map d.toRingHom
    rw [H] at h
    exact h

end SectionConjecture.LocalCover
