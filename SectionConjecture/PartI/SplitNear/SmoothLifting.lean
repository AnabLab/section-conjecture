import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Lifting a congruence to a smooth closed subscheme

In the proof of (eq:splitnear) in draft §4, l.229–234, one detects a point of the
closed curve model after reduction in a larger field. Equal kernels of ring maps
give equal scheme-theoretic images. Smoothness then lifts the resulting point over
the quotient of the smaller valuation ring to an integral point.
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.SplitLocal

/-- A map from a smooth `O`-algebra to `R ⧸ I` lifts to the
`I`-adically complete ring `R`, where `R` is an `O`-algebra via `φ`. -/
private theorem exists_ringHom_lift_of_smooth {O R A : Type} [CommRing O] [CommRing R] [CommRing A]
    (φ : O →+* R) (I : Ideal R) [IsAdicComplete I R]
    (ψ : O →+* A) (hψ : ψ.Smooth) (p : A →+* R ⧸ I)
    (hp : p.comp ψ = (Ideal.Quotient.mk I).comp φ) :
    ∃ q : A →+* R, q.comp ψ = φ ∧ (Ideal.Quotient.mk I).comp q = p := by
  let : Algebra O R := φ.toAlgebra
  let : Algebra O A := ψ.toAlgebra
  have : Algebra.Smooth O A := hψ
  let p' : A →ₐ[O] R ⧸ I :=
    { p with commutes' := fun r => RingHom.congr_fun hp r }
  obtain ⟨q, hq⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete p'
  refine ⟨q.toRingHom, ?_, ?_⟩
  · ext r
    exact q.commutes r
  · exact congrArg AlgHom.toRingHom hq

/-- Lifting `R ⧸ I`-points to `R`-points for an affine smooth scheme over `Spec O`. -/
private theorem exists_lift_of_smooth_affine {O R : Type} [CommRing O] [CommRing R]
    (φ : O →+* R) (I : Ideal R) [IsAdicComplete I R]
    (A : CommRingCat.{0}) (f : Spec A ⟶ Spec (CommRingCat.of O)) [Smooth f]
    (x : Spec (CommRingCat.of (R ⧸ I)) ⟶ Spec A)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp φ))) :
    ∃ y : Spec (CommRingCat.of R) ⟶ Spec A,
      y ≫ f = Spec.map (CommRingCat.ofHom φ) ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y = x := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective f
  obtain ⟨p, rfl⟩ := Spec.map_surjective x
  have hψ : ψ.hom.Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp inferInstance
  have hp : ψ ≫ p = CommRingCat.ofHom ((Ideal.Quotient.mk I).comp φ) :=
    Spec.map_injective (by simpa only [Spec.map_comp] using hx)
  obtain ⟨q, hq, hred⟩ := exists_ringHom_lift_of_smooth φ I ψ.hom hψ p.hom
    (congrArg CommRingCat.Hom.hom hp)
  have hq' : ψ ≫ CommRingCat.ofHom q = CommRingCat.ofHom φ :=
    CommRingCat.hom_ext hq
  have hred' : CommRingCat.ofHom q ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = p :=
    CommRingCat.hom_ext hred
  refine ⟨Spec.map (CommRingCat.ofHom q), ?_, ?_⟩
  · rw [← Spec.map_comp]
    exact congrArg Spec.map hq'
  · rw [← Spec.map_comp]
    exact congrArg Spec.map hred'

/-- An `R ⧸ I`-point of a smooth `O`-scheme lifts to an `R`-point when `R` is
`I`-adically complete. Since `R ⧸ I` is local, the given point factors through any affine open
containing the image of the closed point, which reduces the claim to the affine case. -/
theorem exists_lift_of_smooth_of_isAdicComplete {O R : Type} [CommRing O] [CommRing R]
    [IsLocalRing R] (φ : O →+* R) (I : Ideal R) [IsAdicComplete I R] [IsLocalRing (R ⧸ I)]
    {X : Scheme} (f : X ⟶ Spec (.of O)) [Smooth f] (x : Spec (.of (R ⧸ I)) ⟶ X)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp φ))) :
    ∃ y : Spec (.of R) ⟶ X, y ≫ f = Spec.map (CommRingCat.ofHom φ) ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y = x := by
  have hspec : ∀ z : PrimeSpectrum (R ⧸ I),
      Specializes z (IsLocalRing.closedPoint (R ⧸ I)) :=
    fun z => IsLocalRing.specializes_closedPoint z
  obtain ⟨A, i, hi, y, hy⟩ :=
    Scheme.exists_Spec_apply_eq (x (IsLocalRing.closedPoint (R ⧸ I)))
  have hrange : Set.range x ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    have hz : Specializes z (IsLocalRing.closedPoint (R ⧸ I)) := hspec z
    exact (hz.map x.continuous).mem_open i.isOpenEmbedding.isOpen_range ⟨y, hy⟩
  let x' := IsOpenImmersion.lift i x hrange
  have hx' : x' ≫ i = x := IsOpenImmersion.lift_fac i x hrange
  have hxi : x' ≫ (i ≫ f) =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp φ)) := by
    rw [← Category.assoc, hx', hx]
  obtain ⟨s, hs, hred⟩ := exists_lift_of_smooth_affine φ I A (i ≫ f) x' hxi
  refine ⟨s ≫ i, ?_, ?_⟩
  · simpa only [Category.assoc] using hs
  · rw [← Category.assoc, hred, hx']

private theorem ker_specMap {R S : Type} [CommRing R] [CommRing S] (j : R →+* S) :
    (Spec.map (CommRingCat.ofHom j)).ker = Scheme.IdealSheafData.ofIdealTop
      ((RingHom.ker j).comap (Scheme.ΓSpecIso (.of R)).hom.hom) := by
  rw [Scheme.ker_of_isAffine]
  congr 1
  rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv,
    RingHom.comap_ker, RingEquiv.toRingHom_eq_coe,
    Iso.commRingCatIsoToRingEquiv_toRingHom, ← CommRingCat.hom_comp]
  change RingHom.ker ((Spec.map (CommRingCat.ofHom j)).appTop ≫ _).hom = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

/-- If the restriction of `a` along `j` lands on the closed subscheme `X`, so does its
restriction to the quotient by the kernel of `j`. -/
theorem exists_factor_of_ker_eq {R S : Type} [CommRing R] [CommRing S]
    {X Y : Scheme} (i : X ⟶ Y) [IsClosedImmersion i] (a : Spec (.of R) ⟶ Y)
    (j : R →+* S) (I : Ideal R) (hj : RingHom.ker j = I)
    (b : Spec (.of S) ⟶ X) (hb : b ≫ i = Spec.map (CommRingCat.ofHom j) ≫ a) :
    ∃ x : Spec (.of (R ⧸ I)) ⟶ X,
      x ≫ i = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a := by
  have he : (b ≫ i).ker =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a).ker := by
    rw [hb, Scheme.Hom.ker_comp, Scheme.Hom.ker_comp, ker_specMap, ker_specMap, hj, Ideal.mk_ker]
  have h := (b.le_ker_comp i).trans_eq he
  exact ⟨IsClosedImmersion.lift _ _ h, IsClosedImmersion.lift_fac _ _ h⟩

/-- On a smooth closed subscheme a point known to lie on it after reduction along
`j` can be matched by an integral point, provided the ring is complete at the kernel. -/
theorem exists_congr_of_smooth_closedImmersion
    {O R S : Type} [CommRing O] [CommRing R] [CommRing S] [IsLocalRing R]
    (φ : O →+* R) (j : R →+* S) (I : Ideal R) (hj : RingHom.ker j = I)
    [IsAdicComplete I R] [IsLocalRing (R ⧸ I)]
    {X Y : Over (Spec (.of O))} (i : X ⟶ Y) [IsClosedImmersion i.left] [Smooth X.hom]
    (a : specOver φ ⟶ Y) (b : Spec (.of S) ⟶ X.left)
    (hb : b ≫ i.left = Spec.map (CommRingCat.ofHom j) ≫ a.left) :
    ∃ t : specOver φ ⟶ X, Spec.map (CommRingCat.ofHom j) ≫ t.left ≫ i.left =
      Spec.map (CommRingCat.ofHom j) ≫ a.left := by
  obtain ⟨x, hx⟩ := exists_factor_of_ker_eq i.left a.left j I hj b hb
  have hx' : x ≫ X.hom = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp φ)) := by
    rw [← Over.w i, ← Category.assoc, hx, Category.assoc, Over.w a]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    rfl
  obtain ⟨y, hy, hy'⟩ := exists_lift_of_smooth_of_isAdicComplete φ I X.hom x hx'
  refine ⟨Over.homMk y hy, ?_⟩
  let ψ := Ideal.Quotient.lift I j (by rw [← hj]; exact fun _ h => h)
  have he : Spec.map (CommRingCat.ofHom j) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    rw [← Spec.map_comp]
    rfl
  change Spec.map _ ≫ y ≫ i.left = _
  rw [he, Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))),
    hy', hx, Category.assoc]

end SectionConjecture.SplitLocal
