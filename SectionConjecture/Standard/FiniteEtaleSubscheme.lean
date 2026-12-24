import SectionConjecture.Standard.GaloisTensor
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finite étale subspaces from Galois-stable geometric points

The torsion subgroups used in §4 (splitlocal.tex, l.21–75) are specified by their
geometric points. A stable subset of a finite étale scheme over a field determines
an open and closed subscheme, and the factorization criterion can be tested on points.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "sL" => Over.mk (Spec.algebraMap K L)

/-- The automorphism of the `L`-point of the base induced by an automorphism of `L/K`. -/
noncomputable def specGalHom (σ : L ≃ₐ[K] L) : sL ⟶ sL :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext σ.commutes)

private theorem exists_algEquiv_comp_eq_of_ker_eq [IsAlgClosed L]
    {A : Type} [CommRing A] [Algebra K A] [Module.Finite K A] (f g : A →ₐ[K] L)
    (h : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom) :
    ∃ σ : L ≃ₐ[K] L, σ.toAlgHom.comp f = g := by
  let I := RingHom.ker f.toRingHom
  let _ : IsArtinianRing A := IsArtinianRing.of_finite K A
  let _ : I.IsPrime := RingHom.ker_isPrime _
  let _ : I.IsMaximal := inferInstance
  let _ : Field (A ⧸ I) := Ideal.Quotient.field I
  let _ : Module.Finite K (A ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K I).toLinearMap
      (Ideal.Quotient.mkₐ_surjective K I)
  let f' := Ideal.Quotient.liftₐ I f (fun _ hx ↦ hx)
  let g' := Ideal.Quotient.liftₐ I g (fun x hx ↦ by
    change x ∈ RingHom.ker g.toRingHom
    rw [← h]
    exact hx)
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comp_eq_of_isAlgebraic f' g'
  exact ⟨σ, AlgHom.ext fun x ↦ hσ (Ideal.Quotient.mkₐ K I x)⟩

private theorem finite_over_field_affine
    (X : Over (Spec (.of K))) [IsFinite X.hom] :
    ∃ (R : CommRingCat) (_ : Algebra K R) (e : X.left ≅ Spec R),
      Module.Finite K R ∧ e.inv ≫ X.hom = Spec.algebraMap K R := by
  let _ : IsAffine X.left := isAffine_of_isAffineHom X.hom
  let R := Γ(X.left, ⊤)
  let e := X.left.isoSpec
  let θ := Spec.preimage (e.inv ≫ X.hom)
  let _ : Algebra K R := θ.hom.toAlgebra
  have he : Spec.algebraMap K R = e.inv ≫ X.hom := Spec.map_preimage _
  have hθ : IsFinite (Spec.map θ) := by
    rw [show Spec.map θ = e.inv ≫ X.hom from Spec.map_preimage _]
    infer_instance
  have hfin : (algebraMap K R).Finite := (IsFinite.SpecMap_iff θ).mp hθ
  exact ⟨R, ‹_›, e, RingHom.finite_algebraMap.mp hfin, he.symm⟩

private theorem discreteTopology_of_finite_over_field
    (X : Over (Spec (.of K))) [IsFinite X.hom] : DiscreteTopology X.left := by
  obtain ⟨R, _, e, _, _⟩ := finite_over_field_affine X
  let _ : IsArtinianRing R := IsArtinianRing.of_finite K R
  exact (Scheme.homeoOfIso e.symm).discreteTopology

private theorem exists_specGalHom_comp_eq_of_center_eq [IsAlgClosed L]
    (X : Over (Spec (.of K))) [IsFinite X.hom] (x y : sL ⟶ X)
    (h : x.left (IsLocalRing.closedPoint L) = y.left (IsLocalRing.closedPoint L)) :
    ∃ σ : L ≃ₐ[K] L, specGalHom σ ≫ x = y := by
  obtain ⟨R, _, e, _, he⟩ := finite_over_field_affine X
  have hcomm (z : sL ⟶ X) : (z.left ≫ e.hom) ≫ Spec.algebraMap K R =
      Spec.algebraMap K L := by
    rw [Category.assoc, ← he, Iso.hom_inv_id_assoc]
    exact Over.w z
  let a (z : sL ⟶ X) : R →ₐ[K] L := Spec.homEquivAlgHom ⟨z.left ≫ e.hom, hcomm z⟩
  have ha (z : sL ⟶ X) :
      Spec.map (CommRingCat.ofHom (a z).toRingHom) = z.left ≫ e.hom :=
    Spec.map_preimage _
  have hk (z : sL ⟶ X) : RingHom.ker (a z).toRingHom =
      ((z.left ≫ e.hom) (IsLocalRing.closedPoint L)).asIdeal := by
    rw [← ha z]
    change _ = Ideal.comap (a z).toRingHom (IsLocalRing.maximalIdeal L)
    rw [IsLocalRing.maximalIdeal_eq_bot]
    rfl
  have hker : RingHom.ker (a x).toRingHom = RingHom.ker (a y).toRingHom := by
    rw [hk, hk]
    exact congrArg (fun q ↦ (e.hom q).asIdeal) h
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comp_eq_of_ker_eq (a x) (a y) hker
  refine ⟨σ, Over.OverMorphism.ext ?_⟩
  apply (cancel_mono e.hom).mp
  change (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left) ≫ e.hom = y.left ≫ e.hom
  rw [Category.assoc, ← ha x, ← ha y, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom (σ.toAlgHom.comp (a x)).toRingHom) =
    Spec.map (CommRingCat.ofHom (a y).toRingHom)
  rw [hσ]

/-- A Galois-stable subset of the geometric points of a finite étale scheme over a field
is represented by an open and closed finite étale subscheme. The algebraically closed
field used for geometric points can itself be transcendental over the base field. -/
theorem exists_finiteEtale_subscheme [IsAlgClosed L] (X : Over (Spec (.of K)))
    [IsFinite X.hom] [Etale X.hom] (S : Set (sL ⟶ X))
    (hS : ∀ (σ : L ≃ₐ[K] L) (x : sL ⟶ X), x ∈ S → specGalHom σ ≫ x ∈ S) :
    ∃ (Y : Over (Spec (.of K))) (i : Y ⟶ X), IsOpenImmersion i.left ∧
      IsClosedImmersion i.left ∧ Mono i ∧ IsFinite Y.hom ∧ Etale Y.hom ∧
      Set.range (fun y : sL ⟶ Y ↦ y ≫ i) = S := by
  let _ := discreteTopology_of_finite_over_field X
  let o : Spec (.of L) := IsLocalRing.closedPoint L
  let U : X.left.Opens := ⟨Set.range (fun x : S ↦ x.val.left o), isOpen_discrete _⟩
  let Y := Over.mk (U.ι ≫ X.hom)
  let i : Y ⟶ X := Over.homMk U.ι rfl
  let _ : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _
    (isClosed_discrete _)
  let _ : Subsingleton (sL).left := inferInstanceAs (Subsingleton (PrimeSpectrum L))
  have : Mono i.left := inferInstanceAs (Mono U.ι)
  refine ⟨Y, i, inferInstanceAs (IsOpenImmersion U.ι), ‹_›, Over.mono_of_mono_left i,
    inferInstanceAs (IsFinite (U.ι ≫ X.hom)), inferInstanceAs (Etale (U.ι ≫ X.hom)), ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hy : (y ≫ i).left o ∈ (U : Set X.left) := by
      rw [← U.range_ι]
      exact ⟨y.left o, rfl⟩
    obtain ⟨z, hz⟩ := hy
    obtain ⟨σ, hσ⟩ := exists_specGalHom_comp_eq_of_center_eq X z.val (y ≫ i) hz
    change y ≫ i ∈ S
    rw [← hσ]
    exact hS σ z.val z.property
  · intro hx
    have hU : Set.range x.left ⊆ Set.range U.ι := by
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q o, U.range_ι]
      exact ⟨⟨x, hx⟩, rfl⟩
    let l := IsOpenImmersion.lift U.ι x.left hU
    have hl : l ≫ U.ι = x.left := IsOpenImmersion.lift_fac U.ι x.left hU
    let y : sL ⟶ Y := Over.homMk l (by
      change l ≫ (U.ι ≫ X.hom) = (sL).hom
      rw [← Category.assoc, hl, Over.w])
    exact ⟨y, Over.OverMorphism.ext hl⟩

/-- Every point of a finite scheme over a field admits a geometric point above it. -/
theorem exists_geometricPoint_over_of_finite [IsAlgClosed L]
    (V : Over (Spec (.of K))) [IsFinite V.hom] (z : V.left) :
    ∃ x : sL ⟶ V, x.left (IsLocalRing.closedPoint L) = z := by
  obtain ⟨R, _, e, _, he⟩ := finite_over_field_affine V
  let p : PrimeSpectrum R := e.hom z
  let I := p.asIdeal
  let _ : IsArtinianRing R := IsArtinianRing.of_finite K R
  let _ : I.IsPrime := p.isPrime
  let _ : I.IsMaximal := inferInstance
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  let _ : Module.Finite K (R ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K I).toLinearMap
      (Ideal.Quotient.mkₐ_surjective K I)
  let a : R ⧸ I →ₐ[K] L := IsAlgClosed.lift
  let b := a.comp (Ideal.Quotient.mkₐ K I)
  let j := Spec.map (CommRingCat.ofHom b.toRingHom)
  have hj : j ≫ Spec.algebraMap K R = Spec.algebraMap K L := by
    change Spec.map (CommRingCat.ofHom b.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) = Spec.algebraMap K L
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext b.comp_algebraMap)
  have hp : j (IsLocalRing.closedPoint L) = p := by
    apply PrimeSpectrum.ext
    change Ideal.comap b.toRingHom (IsLocalRing.maximalIdeal L) = I
    rw [IsLocalRing.maximalIdeal_eq_bot]
    ext x
    change a (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I
    constructor
    · intro hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp (a.injective (hx.trans (map_zero a).symm))
    · intro hx
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  refine ⟨Over.homMk (j ≫ e.inv) (by rwa [Category.assoc, he]), ?_⟩
  change e.inv (j (IsLocalRing.closedPoint L)) = z
  rw [hp]
  change (e.hom ≫ e.inv) z = z
  simp

/-- A morphism from a finite scheme over a field factors uniquely through an open immersion
if its geometric points all factor through that immersion. -/
theorem existsUnique_factor_of_geometricPoints [IsAlgClosed L]
    {V X Y : Over (Spec (.of K))} [IsFinite V.hom] (f : V ⟶ X) (i : Y ⟶ X)
    [IsOpenImmersion i.left] (h : ∀ x : sL ⟶ V, ∃ y : sL ⟶ Y, y ≫ i = x ≫ f) :
    ∃! g : V ⟶ Y, g ≫ i = f := by
  have hr : Set.range f.left ⊆ Set.range i.left := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := exists_geometricPoint_over_of_finite (L := L) V z
    obtain ⟨y, hy⟩ := h x
    refine ⟨y.left (IsLocalRing.closedPoint L), ?_⟩
    have hc := congrArg (fun t : sL ⟶ X ↦ t.left (IsLocalRing.closedPoint L)) hy
    change i.left (y.left (IsLocalRing.closedPoint L)) =
      f.left (x.left (IsLocalRing.closedPoint L)) at hc
    exact hc.trans (congrArg f.left hx)
  let l := IsOpenImmersion.lift i.left f.left hr
  have hl : l ≫ i.left = f.left := IsOpenImmersion.lift_fac i.left f.left hr
  let g : V ⟶ Y := Over.homMk l (by rw [← Over.w i, ← Category.assoc, hl, Over.w f])
  have hg : g ≫ i = f := Over.OverMorphism.ext hl
  have : Mono i := Over.mono_of_mono_left i
  exact ⟨g, hg, fun g' hg' ↦ (cancel_mono i).mp (hg'.trans hg.symm)⟩

/-- A morphism from a finite scheme lifts to an open subscheme representing a subset of
geometric points if the image of every geometric point belongs to that subset. -/
theorem exists_factor_of_geometricPoints [IsAlgClosed L]
    {V X Y : Over (Spec (.of K))} [IsFinite V.hom] (f : V ⟶ X) (i : Y ⟶ X)
    [IsOpenImmersion i.left] (S : Set (sL ⟶ X))
    (hS : Set.range (fun y : sL ⟶ Y ↦ y ≫ i) = S)
    (h : ∀ x : sL ⟶ V, x ≫ f ∈ S) : ∃ g : V ⟶ Y, g ≫ i = f :=
  (existsUnique_factor_of_geometricPoints f i (fun x ↦ hS ▸ h x)).exists

end SectionConjecture.Standard
