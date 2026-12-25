import SectionConjecture.PartI.JetRepresentability
import SectionConjecture.PartI.GoodModelsSpecialFibre
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import SectionConjecture.Foundations.ImageProper
import SectionConjecture.AbelianVarieties.WittTwoPoints
import SectionConjecture.PartI.JetSchemes.Finite

/-!
# Arithmetic first-jet schemes (#1244, the steps of Lemma 2.3 `lem:firstjet`)

Draft §2, `intnorms.tex` l.237–311. For a scheme `𝒵` over a ring `O` with a ring map
`θ : O → W(F̄_p)`, `jet(𝒵)` is the `F̄_p`-scheme representing `R ↦ 𝒵(W₂(R))` on `F̄_p`-algebras,
where `W₂(R)` is an `O`-algebra through `θ` (`wittBase`).

* `JetScheme θ 𝒵` is an `F̄_p`-scheme with bijections `jet(𝒵)(R) ≃ 𝒵(W₂(R))`, natural in `R`.
  Natural bijections on all affine points determine it up to unique isomorphism.
* `JetScheme.IsHom J J' f g` says that `g : jet(𝒵) → jet(𝒵')` is the jet of `f : 𝒵 → 𝒵'`.

The following results give the steps of Lemma 2.3.
* `JetScheme.nonempty`: jet schemes exist (draft l.237–249, Greenberg).
* `JetScheme.exists_isHom`: jets of morphisms exist.
* `JetScheme.isClosedImmersion_of_isHom`: jets preserve closed immersions (draft l.249).
* `GoodModels.isClosedImmersion_abel`: the Abel map `𝒳 → 𝒜` is a closed immersion (l.3–9).
* `JetScheme.isProper_image_pow`: the scheme-theoretic image of `[p]` on `jet(𝒜)` is proper
  (draft l.264–267).
* `JetScheme.isFinite_of_isProper_curve`: closed subschemes of `jet(𝒳)` proper over `F̄_p` are
  finite, that is `jet(𝒳)` contains no complete curve (draft l.259–310).

Searched Mathlib, TauCeti and OAI: Mathlib has (truncated) Witt vectors and scheme-theoretic
images, but no Greenberg functor or arithmetic jet space.
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Limits
open scoped MonObj

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

variable {p} {O : Type} [CommRing O]

section ClosedImmersion

/-- A monomorphism of schemes is an isomorphism if every affine point of its target lifts. -/
theorem isIso_of_affine_points_surjective {X Y : Scheme} (f : X ⟶ Y) [Mono f]
    (h : ∀ R : CommRingCat, Function.Surjective (fun t : Spec R ⟶ X ↦ t ≫ f)) :
    IsIso f := by
  let 𝒰 := Y.affineOpenCover.openCover
  have hl (i : 𝒰.I₀) : ∃ t : 𝒰.X i ⟶ X, t ≫ f = 𝒰.f i :=
    h (Y.affineOpenCover.X i) (𝒰.f i)
  choose g hg using hl
  have hc (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    apply (cancel_mono f).mp
    rw [Category.assoc, Category.assoc, hg i, hg j, pullback.condition]
  let v := 𝒰.glueMorphisms g hc
  have hv : v ≫ f = 𝟙 Y := by
    apply 𝒰.hom_ext
    intro i
    change 𝒰.f i ≫ 𝒰.glueMorphisms g hc ≫ f = 𝒰.f i ≫ 𝟙 Y
    rw [Scheme.Cover.ι_glueMorphisms_assoc, hg, Category.comp_id]
  refine ⟨⟨v, ?_, hv⟩⟩
  apply (cancel_mono f).mp
  rw [Category.assoc, hv, Category.comp_id, Category.id_comp]

private theorem coeff_truncatedWittMap {R T : Type} [CommRing R] [CommRing T]
    (φ : R →+* T) (x : TruncatedWittVector p 2 R) (i : Fin 2) :
    (truncatedWittMap p φ x).coeff i = φ (x.coeff i) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R x
  rw [truncatedWittMap_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.map_coeff]

private def wittCoeffIdeal {R : Type} [CommRing R]
    (I : Ideal (TruncatedWittVector p 2 R)) : Ideal R :=
  Ideal.span {r | ∃ x ∈ I, ∃ i : Fin 2, x.coeff i = r}

private theorem wittCoeffIdeal_le_ker_iff {R T : Type} [CommRing R] [CommRing T]
    (I : Ideal (TruncatedWittVector p 2 R)) (φ : R →+* T) :
    wittCoeffIdeal I ≤ RingHom.ker φ ↔ I ≤ RingHom.ker (truncatedWittMap p φ) := by
  constructor
  · intro h x hx
    apply RingHom.mem_ker.mpr
    ext i
    rw [coeff_truncatedWittMap, TruncatedWittVector.coeff_zero]
    exact RingHom.mem_ker.mp (h (Ideal.subset_span ⟨x, hx, i, rfl⟩))
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨x, hx, i, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [← coeff_truncatedWittMap, RingHom.mem_ker.mp (h hx), TruncatedWittVector.coeff_zero]

private theorem exists_spec_quotient_factor_iff {R T : Type} [CommRing R] [CommRing T]
    (I : Ideal R) (φ : R →+* T) :
    (∃ h : Spec (.of T) ⟶ Spec (.of (R ⧸ I)),
      h ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = Spec.map (CommRingCat.ofHom φ)) ↔
    I ≤ RingHom.ker φ := by
  constructor
  · rintro ⟨h, hf⟩
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective h
    have he := Spec.map_injective (by simpa only [← Spec.map_comp] using hf)
    intro x hx
    have he' := congrArg (fun a : CommRingCat.of R ⟶ CommRingCat.of T ↦ a.hom x) he
    exact RingHom.mem_ker.mpr (he'.symm.trans (by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]))
  · intro h
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I φ h)), ?_⟩
    rw [← Spec.map_comp]
    rfl

private theorem exists_ideal_of_closed_immersion {X Y : Scheme} (f : X ⟶ Y)
    [IsClosedImmersion f] {R : Type} [CommRing R] (ξ : Spec (.of R) ⟶ Y) :
    ∃ I : Ideal R, ∀ {T : Type} [CommRing T] (φ : R →+* T),
      (∃ h : Spec (.of T) ⟶ X, h ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ ξ) ↔
        I ≤ RingHom.ker φ := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp
    (inferInstance : IsClosedImmersion (pullback.snd f ξ))
  refine ⟨I, fun {T} _ φ ↦ ?_⟩
  rw [← exists_spec_quotient_factor_iff I φ]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨pullback.lift h (Spec.map (CommRingCat.ofHom φ)) hh ≫ e.hom, ?_⟩
    rw [Category.assoc, ← he, pullback.lift_snd]
  · rintro ⟨u, hu⟩
    refine ⟨u ≫ e.inv ≫ pullback.fst f ξ, ?_⟩
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.inv,
      he, Iso.inv_hom_id_assoc, ← Category.assoc, hu]

private theorem exists_over_factor_iff {S : Scheme} {X Y T : Over S} (f : X ⟶ Y) (ξ : T ⟶ Y) :
    (∃ h : T ⟶ X, h ≫ f = ξ) ↔ (∃ h : T.left ⟶ X.left, h ≫ f.left = ξ.left) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.left, rfl⟩
  · rintro ⟨h, hh⟩
    refine ⟨Over.homMk h ?_, Over.OverMorphism.ext hh⟩
    rw [← Over.w f, ← Category.assoc, hh, Over.w ξ]

private theorem isClosedImmersion_pullback_of_affine_ideal {k R : Type} [Field k] [CommRing R]
    [Algebra k R] {X Y : Over (Spec (.of k))} (g : X ⟶ Y)
    (ξ : specOver (algebraMap k R) ⟶ Y) (I : Ideal R)
    (hc : ∀ (T : Type) [CommRing T] [Algebra k T] (φ : R →ₐ[k] T),
      (∃ u : specOver (algebraMap k T) ⟶ X,
        u ≫ g = specOverMap φ.toRingHom φ.comp_algebraMap ≫ ξ) ↔ I ≤ RingHom.ker φ.toRingHom)
    (hinj : ∀ (T : Type) [CommRing T] [Algebra k T],
      Function.Injective (fun u : specOver (algebraMap k T) ⟶ X ↦ u ≫ g)) :
    IsClosedImmersion (pullback.snd g.left ξ.left) := by
  let q := Ideal.Quotient.mkₐ k I
  have hq : I ≤ RingHom.ker q.toRingHom := fun x hx ↦
    RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  obtain ⟨u, hu⟩ := (hc (R ⧸ I) q).mpr hq
  have hu' : u.left ≫ g.left = Spec.map (CommRingCat.ofHom q.toRingHom) ≫ ξ.left :=
    congrArg Over.Hom.left hu
  let j := pullback.lift u.left (Spec.map (CommRingCat.ofHom q.toRingHom)) hu'
  have hj : j ≫ pullback.snd g.left ξ.left = Spec.map (CommRingCat.ofHom q.toRingHom) :=
    pullback.lift_snd _ _ _
  have : Mono (j ≫ pullback.snd g.left ξ.left) := by
    rw [hj]
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom q.toRingHom)) :=
      IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
    infer_instance
  have : Mono j := ⟨fun a b hab ↦ (cancel_mono (j ≫ pullback.snd g.left ξ.left)).mp
    (by rw [← Category.assoc, hab, Category.assoc])⟩
  have : IsIso j := isIso_of_affine_points_surjective j fun T z ↦ by
    let π := pullback.snd g.left ξ.left
    let α := (Spec.preimage (z ≫ π)).hom
    let : Algebra k T := (α.comp (algebraMap k R)).toAlgebra
    let φ : R →ₐ[k] T := { α with commutes' := fun _ ↦ rfl }
    have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) = z ≫ π := Spec.map_preimage _
    let v : specOver (algebraMap k T) ⟶ X := Over.homMk
      (z ≫ pullback.fst g.left ξ.left) (by
        change (z ≫ pullback.fst g.left ξ.left) ≫ X.hom =
          Spec.map (CommRingCat.ofHom (algebraMap k T))
        rw [Category.assoc, ← Over.w g, pullback.condition_assoc, Over.w ξ]
        change z ≫ π ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = _
        rw [← Category.assoc, ← hφ, ← Spec.map_comp]
        rfl)
    have hv : v ≫ g = specOverMap φ.toRingHom φ.comp_algebraMap ≫ ξ := by
      apply Over.OverMorphism.ext
      change (z ≫ pullback.fst g.left ξ.left) ≫ g.left =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ξ.left
      rw [Category.assoc, pullback.condition, hφ, Category.assoc]
    have hI := (hc T φ).mp ⟨v, hv⟩
    let ψ := Ideal.Quotient.liftₐ I φ fun x hx ↦ RingHom.mem_ker.mp (hI hx)
    have hψ : ψ.comp q = φ := Ideal.Quotient.liftₐ_comp I φ _
    let w := specOverMap ψ.toRingHom ψ.comp_algebraMap
    have hw : w ≫ specOverMap q.toRingHom q.comp_algebraMap =
        specOverMap φ.toRingHom φ.comp_algebraMap := by
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom q.toRingHom) =
        Spec.map (CommRingCat.ofHom φ.toRingHom)
      rw [← Spec.map_comp]
      exact congrArg (fun (g' : R →ₐ[k] T) ↦ Spec.map (CommRingCat.ofHom g'.toRingHom)) hψ
    refine ⟨w.left, ?_⟩
    apply pullback.hom_ext
    · have hwu : w ≫ u = v := hinj T (by
        change (w ≫ u) ≫ g = v ≫ g
        rw [Category.assoc, hu, ← Category.assoc, hw, hv])
      rw [Category.assoc, pullback.lift_fst]
      exact congrArg Over.Hom.left hwu
    · rw [Category.assoc, hj]
      exact (congrArg Over.Hom.left hw).trans hφ
  refine IsClosedImmersion.Spec_iff.mpr ⟨I, (asIso j).symm, ?_⟩
  change pullback.snd g.left ξ.left = inv j ≫ Spec.map (CommRingCat.ofHom q.toRingHom)
  rw [← hj, IsIso.inv_hom_id_assoc]

end ClosedImmersion

/-- **Jets preserve closed immersions** (draft §2 l.249). If `f : 𝒵 → 𝒵'` is a closed immersion,
so is its jet: a `W₂(R)`-point of `𝒵'` lies on `𝒵` exactly when the two Witt components of the
local equations of `𝒵` vanish on it. -/
theorem JetScheme.isClosedImmersion_of_isHom {θ : O →+* WittVector p F̄}
    {𝒵 𝒵' : Over (Spec (.of O))} (J : JetScheme p θ 𝒵) (J' : JetScheme p θ 𝒵') (f : 𝒵 ⟶ 𝒵')
    [IsClosedImmersion f.left] (g : J.sch ⟶ J'.sch) (hg : J.IsHom J' f g) :
    IsClosedImmersion g.left := by
  let 𝒰 := J'.sch.left.affineOpenCover
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) 𝒰.openCover fun i ↦ ?_
  let := AffinePoints.chartAlgebra (𝒰.f i ≫ J'.sch.hom)
  let ξ := AffinePoints.chartPoint (𝒰.f i)
  change IsClosedImmersion (pullback.snd g.left ξ.left)
  let ξ' := J'.equiv (𝒰.X i) ξ
  obtain ⟨I, hI⟩ := exists_ideal_of_closed_immersion f.left ξ'.left
  refine isClosedImmersion_pullback_of_affine_ideal g ξ (wittCoeffIdeal I) ?_ ?_
  · intro T _ _ φ
    rw [wittCoeffIdeal_le_ker_iff, ← hI]
    let t := specOverMap (truncatedWittMap p φ.toRingHom) (truncatedWittMap_comp_wittBase p θ φ)
    change _ ↔ ∃ h, h ≫ f.left = (t ≫ ξ').left
    refine Iff.trans ?_ (exists_over_factor_iff f (t ≫ ξ'))
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨J.equiv T u, ?_⟩
      rw [← hg, hu, J'.equiv_naturality]
    · rintro ⟨u, hu⟩
      refine ⟨(J.equiv T).symm u, (J'.equiv T).injective ?_⟩
      rw [hg, Equiv.apply_symm_apply, J'.equiv_naturality, hu]
  · intro T _ _ a b hab
    have hab' := congrArg (J'.equiv T) hab
    rw [hg, hg] at hab'
    have : Mono f := Over.mono_of_mono_left f
    exact (J.equiv T).injective ((cancel_mono f).mp hab')

section Diagonal

open MonoidalCategory CartesianMonoidalCategory

/-- The square of the jet scheme represents the jets of the square, since an
`R`-point of either amounts to two `W₂(R)`-points of the original scheme. -/
private def JetScheme.square {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) : JetScheme p θ (𝒵 ⊗ 𝒵) where
  sch := J.sch ⊗ J.sch
  equiv R := liftEquiv.symm.trans (((J.equiv R).prodCongr (J.equiv R)).trans liftEquiv)
  equiv_naturality := by
    intro R R' _ _ _ _ φ ξ
    change lift (J.equiv R' ((_ ≫ ξ) ≫ fst _ _)) (J.equiv R' ((_ ≫ ξ) ≫ snd _ _)) =
      _ ≫ lift (J.equiv R (ξ ≫ fst _ _)) (J.equiv R (ξ ≫ snd _ _))
    rw [Category.assoc, Category.assoc, J.equiv_naturality, J.equiv_naturality, comp_lift]

/-- **Jets are separated** (Bertapelle–González-Avilés, *The Greenberg functor revisited*,
Eur. J. Math. 4 (2018), arXiv:1311.0051, Prop. 11.3(iii); Greenberg, *Schemata over local rings*,
Ann. of Math. 73 (1961)). If `𝒵` is separated over `O`, then `jet(𝒵)` is separated over `F̄_p`:
by Yoneda `jet(𝒵)` is the Greenberg realization (loc. cit. Prop.-Def. 7.10) over `W₂(F̄_p)` of the
base change of `𝒵` along `O → W(F̄_p) → W₂(F̄_p)`, and the Greenberg functor preserves fibre
products and closed immersions, hence the diagonal being a closed immersion. Searched Mathlib,
TauCeti and OAI: no Greenberg functor or arithmetic jet space. -/
theorem JetScheme.isSeparated {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) [IsSeparated 𝒵.hom] : IsSeparated J.sch.hom := by
  let d := lift (𝟙 𝒵) (𝟙 𝒵)
  let e := lift (𝟙 J.sch) (𝟙 J.sch)
  have : IsClosedImmersion d.left :=
    inferInstanceAs (IsClosedImmersion (pullback.diagonal 𝒵.hom))
  refine ⟨J.isClosedImmersion_of_isHom J.square d e ?_⟩
  intro R _ _ ξ
  change lift (J.equiv R ((ξ ≫ e) ≫ fst _ _)) (J.equiv R ((ξ ≫ e) ≫ snd _ _)) =
    J.equiv R ξ ≫ d
  simp only [d, e, lift_fst, lift_snd, Category.comp_id, comp_lift]

end Diagonal

section FiniteType

variable (p)

/-- A length-two Witt point of a finite-type affine scheme descends to the subalgebra
generated by the Witt coordinates of a finite set of algebra generators
(draft §2, `intnorms.tex` l.237–249). -/
private theorem exists_finiteType_wittLift (θ : O →+* WittVector p F̄) {B R : Type}
    [CommRing B] [CommRing R] [Algebra F̄ R] (ψ : O →+* B) (hψ : ψ.FiniteType)
    (f : B →+* TruncatedWittVector p 2 R) (hf : f.comp ψ = wittBase p θ R) :
    ∃ (S : Subalgebra F̄ R) (_ : Algebra.FiniteType F̄ S)
      (g : B →+* TruncatedWittVector p 2 S),
      g.comp ψ = wittBase p θ S ∧ (truncatedWittMap p S.val.toRingHom).comp g = f := by
  classical
  let : Algebra O B := ψ.toAlgebra
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType O B from hψ).out
  let coeff (x : B × Fin 2) : R := (f x.1).coeff x.2
  let t := (s.product (Finset.univ : Finset (Fin 2))).image coeff
  let S : Subalgebra F̄ R := Algebra.adjoin F̄ (t : Set R)
  let j := truncatedWittMap p S.val.toRingHom
  have hj : Function.Injective j := by
    intro x y hxy
    apply TruncatedWittVector.ext
    intro i
    apply Subtype.ext
    have h := congrArg (fun z : TruncatedWittVector p 2 R ↦ z.coeff i) hxy
    simp only [j, truncatedWittMap_coeff] at h
    exact h
  have hbase : j.comp (wittBase p θ S) = wittBase p θ R :=
    truncatedWittMap_comp_wittBase p θ S.val
  have hmem (b : B) : f b ∈ j.range := by
    have hb : b ∈ Algebra.adjoin O (s : Set B) := by
      simp [hs]
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      have hcoeff (i : Fin 2) : (f x).coeff i ∈ S := by
        apply Algebra.subset_adjoin
        exact Finset.mem_image.mpr
          ⟨(x, i), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
      refine ⟨TruncatedWittVector.mk p (fun i ↦ ⟨(f x).coeff i, hcoeff i⟩), ?_⟩
      apply TruncatedWittVector.ext
      intro i
      simp only [j, truncatedWittMap_coeff, TruncatedWittVector.coeff_mk]
      rfl
    | algebraMap a =>
      refine ⟨wittBase p θ S a, ?_⟩
      exact (DFunLike.congr_fun hbase a).trans (DFunLike.congr_fun hf a).symm
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ hxy ↦ hj (congrArg Subtype.val hxy), j.rangeRestrict_surjective⟩
  let g := e.symm.toRingHom.comp (f.codRestrict j.range hmem)
  have hg : j.comp g = f := by
    ext1 b
    exact congrArg Subtype.val (e.apply_symm_apply ((f.codRestrict j.range hmem) b))
  refine ⟨S, Algebra.FiniteType.adjoin_of_finite t.finite_toSet, g, ?_, hg⟩
  ext1 a
  apply hj
  exact (DFunLike.congr_fun hg (ψ a)).trans
    ((DFunLike.congr_fun hf a).trans (DFunLike.congr_fun hbase a).symm)

/-- For an affine target, the universal Witt point of a chart descends to a
finitely generated subalgebra. Its open immersion factors through the spectrum of
that subalgebra, so the chart is locally of finite type over the residue field. -/
private theorem JetScheme.locallyOfFiniteType_specOver {θ : O →+* WittVector p F̄}
    (B : CommRingCat.{0}) (ψ : CommRingCat.of O ⟶ B) (hψ : ψ.hom.FiniteType)
    (J : JetScheme p θ (specOver ψ.hom)) : LocallyOfFiniteType J.sch.hom := by
  let U := J.sch.left.affineOpenCover
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) U.openCover fun i ↦ ?_
  let R := U.X i
  let := AffinePoints.chartAlgebra (U.f i ≫ J.sch.hom)
  let x := AffinePoints.chartPoint (U.f i)
  let w := J.equiv R x
  obtain ⟨f, hf⟩ := Spec.map_surjective w.left
  have hbase : f.hom.comp ψ.hom = wittBase p θ R := by
    have e : ψ ≫ f = CommRingCat.ofHom (wittBase p θ R) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hf]
      exact Over.w w
    exact congrArg CommRingCat.Hom.hom e
  obtain ⟨S, hS, g, hg, he⟩ := exists_finiteType_wittLift p θ ψ.hom hψ f.hom hbase
  let u := specOverMap S.val.toRingHom S.val.comp_algebraMap
  let v : specOver (wittBase p θ S) ⟶ specOver ψ.hom :=
    Over.homMk (Spec.map (CommRingCat.ofHom g)) (by
      change Spec.map _ ≫ Spec.map ψ = Spec.map (CommRingCat.ofHom _)
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hg))
  let y := (J.equiv S).symm v
  have hxy : u ≫ y = x := by
    apply (J.equiv R).injective
    rw [J.equiv_naturality, Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (truncatedWittMap p S.val.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom g) = w.left
    rw [← Spec.map_comp, ← hf]
    exact congrArg Spec.map (CommRingCat.hom_ext he)
  have heq : u.left ≫ y.left = U.f i := congrArg Over.Hom.left hxy
  have : IsOpenImmersion (u.left ≫ y.left) := heq.symm ▸ U.map_prop i
  have : LocallyOfFiniteType u.left := locallyOfFiniteType_of_comp _ y.left
  have : LocallyOfFiniteType (specOver (algebraMap F̄ S)).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr hS)
  change LocallyOfFiniteType (U.f i ≫ J.sch.hom)
  rw [← heq, Category.assoc, Over.w y]
  exact locallyOfFiniteType_comp _ _

end FiniteType

/-- **Jets are locally of finite type** (Bertapelle–González-Avilés, *The Greenberg functor
revisited*, Eur. J. Math. 4 (2018), arXiv:1311.0051, Prop.-Def. 7.10 and Prop. 11.3(iv);
Greenberg, *Schemata over local rings*, Ann. of Math. 73 (1961)). If `𝒵` is locally of finite
type over `O`, then so is `jet(𝒵)` over `F̄_p`: on an affine chart `O[x₁, …, xₙ]/(fⱼ)` it is
`F̄_p[x₁₀, x₁₁, …, xₙ₀, xₙ₁]` modulo the two Witt components of each `fⱼ` (draft §2 l.244–246).
Searched Mathlib, TauCeti and OAI: no Greenberg functor or arithmetic jet space. -/
theorem JetScheme.locallyOfFiniteType {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) [LocallyOfFiniteType 𝒵.hom] : LocallyOfFiniteType J.sch.hom := by
  let U := 𝒵.left.affineOpenCover
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (f := J.sch.hom) (U.openCover.pullback₁ J.reduction) ?_
  intro i
  let ψ : CommRingCat.of O ⟶ U.X i := Spec.preimage (U.f i ≫ 𝒵.hom)
  have : IsOpenImmersion (U.f i) := U.map_prop i
  have hψ : Spec.map ψ = U.f i ≫ 𝒵.hom := Spec.map_preimage _
  have hft : ψ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (by
    rw [hψ]
    exact locallyOfFiniteType_comp (U.f i) 𝒵.hom)
  let f : specOver ψ.hom ⟶ 𝒵 := Over.homMk (U.f i) hψ.symm
  have : IsOpenImmersion f.left := ‹IsOpenImmersion (U.f i)›
  have : IsAffine (specOver ψ.hom).left := isAffine_Spec (U.X i)
  obtain ⟨L, -⟩ := JetScheme.exists_affine p θ (specOver ψ.hom)
  have : LocallyOfFiniteType L.sch.hom :=
    JetScheme.locallyOfFiniteType_specOver p (U.X i) ψ hft L
  have hpb := L.isPullback_map_reduction J f
  change LocallyOfFiniteType (pullback.fst J.reduction f.left ≫ J.sch.hom)
  rw [← hpb.isoPullback_inv_fst_assoc, Over.w (L.map J f)]
  infer_instance

variable (p) in
/-- The special fibre `𝒵 ⊗_O F̄_p` of `𝒵`, along `O → W(F̄_p) → F̄_p` (`θ`, then the first Witt
coordinate). Its `R`-points are the `R`-points of `𝒵`, where `R` is an `O`-algebra through
`O → F̄_p → R`, that is through `wittBase` and `W₂(R) → R`. -/
def jetSpecialFibre (θ : O →+* WittVector p F̄) (𝒵 : Over (Spec (.of O))) : Over (Spec (.of F̄)) :=
  Over.mk (Limits.pullback.snd 𝒵.hom
    (Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ))))

instance {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))} [IsProper 𝒵.hom] :
    IsProper (jetSpecialFibre p θ 𝒵).hom := by
  dsimp [jetSpecialFibre]; infer_instance

section SpecialReduction

variable {θ : O →+* WittVector p (AlgebraicClosure (ZMod p))} {𝒵 : Over (Spec (.of O))}

/-- Reduction along the zeroth Witt coordinate lies over the residue map induced by `θ`. -/
theorem JetScheme.reduction_comp_hom (J : JetScheme p θ 𝒵) :
    J.reduction ≫ 𝒵.hom =
      J.sch.hom ≫ Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ)) := by
  apply AffinePoints.left_ext
  intro R _ _ x
  rw [← Category.assoc, J.reduction_apply, Category.assoc, Over.w,
    ← Category.assoc, Over.w]
  change Spec.map (CommRingCat.ofHom (wittZero p R)) ≫
    Spec.map (CommRingCat.ofHom (wittBase p θ R)) =
    Spec.map (CommRingCat.ofHom (algebraMap F̄ R)) ≫ _
  have h : (wittZero p R).comp (wittBase p θ R) =
      (algebraMap F̄ R).comp (WittVector.constantCoeff.comp θ) := by
    ext a
    simp [wittBase, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

/-- Projection from first jets to the geometric special fibre (draft §2 l.259–264). -/
def JetScheme.specialReduction (J : JetScheme p θ 𝒵) :
    J.sch ⟶ jetSpecialFibre p θ 𝒵 :=
  Over.homMk (pullback.lift J.reduction J.sch.hom J.reduction_comp_hom)
    (pullback.lift_snd _ _ _)

/-- The projection to the special fibre factors reduction to the model. -/
theorem JetScheme.specialReduction_fst (J : JetScheme p θ 𝒵) :
    J.specialReduction.left ≫
      pullback.fst 𝒵.hom (Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ))) =
        J.reduction :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- Reduction of first jets to the original scheme is affine, by the affine construction and
its compatibility with open charts (draft §2 l.244–249, l.259–264). -/
theorem JetScheme.isAffineHom_reduction (J : JetScheme p θ 𝒵) : IsAffineHom J.reduction := by
  let U := 𝒵.left.affineOpenCover
  refine HasAffineProperty.of_openCover (P := @IsAffineHom) (f := J.reduction)
    U.openCover ?_
  intro i
  let ψ : CommRingCat.of O ⟶ U.X i := Spec.preimage (U.f i ≫ 𝒵.hom)
  have hψ : Spec.map ψ = U.f i ≫ 𝒵.hom := Spec.map_preimage _
  let f : specOver ψ.hom ⟶ 𝒵 := Over.homMk (U.f i) hψ.symm
  have : IsOpenImmersion f.left := U.map_prop i
  have : IsAffine (specOver ψ.hom).left := isAffine_Spec (U.X i)
  obtain ⟨L, hL⟩ := JetScheme.exists_affine p θ (specOver ψ.hom)
  have hpb := L.isPullback_map_reduction J f
  change IsAffine (pullback J.reduction f.left)
  exact IsAffine.of_isIso hpb.isoPullback.inv

/-- First-jet projection is affine, so proper closed subschemes are finite over
the special fibre (draft §2 l.305–307). -/
theorem JetScheme.isAffineHom_specialReduction (J : JetScheme p θ 𝒵) :
    IsAffineHom J.specialReduction.left := by
  let c := Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ))
  let π : (jetSpecialFibre p θ 𝒵).left ⟶ 𝒵.left := pullback.fst 𝒵.hom c
  have hc : IsSeparated c := inferInstanceAs (IsSeparated (Spec.map _))
  have : IsSeparated π := inferInstanceAs (IsSeparated (pullback.fst 𝒵.hom c))
  have : IsAffineHom (J.specialReduction.left ≫ π) :=
    J.specialReduction_fst.symm ▸ J.isAffineHom_reduction
  exact IsAffineHom.of_comp J.specialReduction.left π

end SpecialReduction

/-- **`[p]` on `jet(𝒜)` factors through the special fibre** (draft §2 l.259–267: "the kernel of
`W₂(R) → R` is square-zero with scalar action by `p`-th powers … For `jet(𝒜)` the kernel over
zero is a vector group killed by `p`. Thus `[p]` factors through the projective special fibre of
`𝒜`"). Let `𝒜` be an abelian scheme over `O` and `P` the jet of `[p]`. Then `P = r ≫ s` with
`r : jet(𝒜) → 𝒜 ⊗ F̄_p` the reduction `𝒜(W₂(R)) → 𝒜(R)` and `s : 𝒜 ⊗ F̄_p → jet(𝒜)` sending
`a ∈ 𝒜(R)` to `p·ã` for any lift `ã ∈ 𝒜(W₂(R))`.

Needs further decomposition: (1) the ideal `V(R) = ker(W₂(R) → R)` is square-zero and killed by
`p`, so the kernel of `𝒜(W₂(R)) → 𝒜(R)` is `Hom(e^*Ω_𝒜, V(R))` and is killed by `p` (deformation
theory; Bertapelle–González-Avilés, arXiv:1311.0051, (14.16)–(14.17)); (2) lifts `ã` exist since
`𝒜` is smooth (Stacks 02H6); (3) the natural maps on `R`-points glue to `r` and `s`
(`AffinePoints.glue`). -/
theorem JetScheme.exists_pow_eq_comp {k : Type} [Field k] {A : SAV.AbVar k}
    {O : ValuationSubring k} {θ : O →+* WittVector p F̄} (𝒜 : A.GoodModel O)
    (J : JetScheme p θ 𝒜.sch) (P : J.sch ⟶ J.sch) (hP : J.IsHom J (𝟙 𝒜.sch ^ p) P) :
    ∃ (r : J.sch ⟶ jetSpecialFibre p θ 𝒜.sch) (s : jetSpecialFibre p θ 𝒜.sch ⟶ J.sch),
      P = r ≫ s := by
  let F := jetSpecialFibre p θ 𝒜.sch
  let c : O →+* F̄ := WittVector.constantCoeff.comp θ
  have hpR (R : Type) [CommRing R] [Algebra F̄ R] : (p : R) = 0 := by
    rw [← map_natCast ((algebraMap F̄ R).comp (algebraMap (ZMod p) F̄)),
      CharP.cast_eq_zero (ZMod p) p, map_zero]
  have hbase (R : Type) [CommRing R] [Algebra F̄ R] :
      (wittReduction p R).comp (wittBase p θ R) = (algebraMap F̄ R).comp c := by
    ext a
    simp [wittBase, c, WittVector.coeff_truncate, WittVector.map_coeff]
  have hc {R R' : Type} [CommRing R] [Algebra F̄ R] [CommRing R'] [Algebra F̄ R']
      (φ : R →ₐ[F̄] R') : φ.toRingHom.comp ((algebraMap F̄ R).comp c) = (algebraMap F̄ R').comp c :=
    RingHom.ext fun _ ↦ φ.commutes _
  -- the points of the special fibre over `R` are the points of `𝒜` over `O → F̄_p → R`
  let π₁ : F.left ⟶ 𝒜.sch.left := pullback.fst _ _
  have hπ : π₁ ≫ 𝒜.sch.hom = F.hom ≫ Spec.map (CommRingCat.ofHom c) := pullback.condition
  have hspec (R : Type) [CommRing R] [Algebra F̄ R] :
      Spec.map (CommRingCat.ofHom ((algebraMap F̄ R).comp c)) =
        Spec.map (CommRingCat.ofHom (algebraMap F̄ R)) ≫ Spec.map (CommRingCat.ofHom c) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  let lift (R : Type) [CommRing R] [Algebra F̄ R]
      (y : specOver ((algebraMap F̄ R).comp c) ⟶ 𝒜.sch) : Spec (.of R) ⟶ F.left :=
    pullback.lift y.left (Spec.map (CommRingCat.ofHom (algebraMap F̄ R)))
      ((Over.w y).trans (hspec R))
  have hlift₁ (R : Type) [CommRing R] [Algebra F̄ R]
      (y : specOver ((algebraMap F̄ R).comp c) ⟶ 𝒜.sch) : lift R y ≫ π₁ = y.left :=
    pullback.lift_fst _ _ _
  have hlift₂ (R : Type) [CommRing R] [Algebra F̄ R]
      (y : specOver ((algebraMap F̄ R).comp c) ⟶ 𝒜.sch) :
      lift R y ≫ F.hom = Spec.map (CommRingCat.ofHom (algebraMap F̄ R)) :=
    pullback.lift_snd _ _ _
  let e (R : Type) [CommRing R] [Algebra F̄ R] :
      (SAV.spec F̄ R ⟶ F) ≃ (specOver ((algebraMap F̄ R).comp c) ⟶ 𝒜.sch) :=
    { toFun := fun ξ ↦ Over.homMk (ξ.left ≫ π₁) (by
        change (ξ.left ≫ π₁) ≫ 𝒜.sch.hom = Spec.map (CommRingCat.ofHom ((algebraMap F̄ R).comp c))
        rw [Category.assoc, hπ, ← Category.assoc, Over.w ξ]
        exact (hspec R).symm)
      invFun := fun y ↦ Over.homMk (lift R y) (hlift₂ R y)
      left_inv := fun ξ ↦ Over.OverMorphism.ext (pullback.hom_ext (hlift₁ R _)
        ((hlift₂ R _).trans (Over.w ξ).symm))
      right_inv := fun y ↦ Over.OverMorphism.ext (hlift₁ R y) }
  have he {R R' : Type} [CommRing R] [Algebra F̄ R] [CommRing R'] [Algebra F̄ R']
      (φ : R →ₐ[F̄] R') (ξ : SAV.spec F̄ R ⟶ F) :
      e R' (SAV.specMap φ ≫ ξ) = specOverMap φ.toRingHom (hc φ) ≫ e R ξ :=
    Over.OverMorphism.ext (Category.assoc _ _ _)
  have hsq {R R' : Type} [CommRing R] [Algebra F̄ R] [CommRing R'] [Algebra F̄ R']
      (φ : R →ₐ[F̄] R') :
      specOverMap (wittReduction p R') (hbase R') ≫
          specOverMap (truncatedWittMap p φ.toRingHom) (truncatedWittMap_comp_wittBase p θ φ) =
        specOverMap φ.toRingHom (hc φ) ≫ specOverMap (wittReduction p R) (hbase R) := by
    apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp [coeff_truncatedWittMap]
  -- `r`: reduction `𝒜(W₂(R)) → 𝒜(R)`
  let Φr (R : Type) [CommRing R] [Algebra F̄ R] (ξ : SAV.spec F̄ R ⟶ J.sch) : SAV.spec F̄ R ⟶ F :=
    (e R).symm (specOverMap (wittReduction p R) (hbase R) ≫ J.equiv R ξ)
  have hΦr : AffinePoints.IsNat Φr := by
    apply AffinePoints.isNat_of_specMap
    intro R R' _ _ _ _ φ ξ
    apply (e R').injective
    simp only [Φr, Equiv.apply_symm_apply]
    rw [he, Equiv.apply_symm_apply]
    change _ ≫ J.equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫ ξ) = _
    rw [J.equiv_naturality, ← Category.assoc, hsq, Category.assoc]
  -- `s`: `p` times any lift to `W₂(R)`
  let L (R : Type) [CommRing R] [Algebra F̄ R] (y : specOver ((algebraMap F̄ R).comp c) ⟶ 𝒜.sch) :
      specOver (wittBase p θ R) ⟶ 𝒜.sch :=
    (𝒜.exists_wittLift (hbase R) (hpR R) y).choose
  have hL (R : Type) [CommRing R] [Algebra F̄ R] (y : specOver ((algebraMap F̄ R).comp c) ⟶ 𝒜.sch) :
      specOverMap _ (hbase R) ≫ L R y = y :=
    (𝒜.exists_wittLift (hbase R) (hpR R) y).choose_spec
  let Φs (R : Type) [CommRing R] [Algebra F̄ R] (ξ : SAV.spec F̄ R ⟶ F) : SAV.spec F̄ R ⟶ J.sch :=
    (J.equiv R).symm (L R (e R ξ) ^ p)
  have hΦs : AffinePoints.IsNat Φs := by
    apply AffinePoints.isNat_of_specMap
    intro R R' _ _ _ _ φ ξ
    apply (J.equiv R').injective
    change J.equiv R' ((J.equiv R').symm _) =
      J.equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫ (J.equiv R).symm _)
    rw [Equiv.apply_symm_apply, J.equiv_naturality, Equiv.apply_symm_apply, MonObj.comp_pow]
    apply 𝒜.pow_eq_of_wittReduction (hbase R') (hpR R')
    rw [hL, he, ← Category.assoc, hsq, Category.assoc, hL]
  refine ⟨AffinePoints.glue Φr hΦr, AffinePoints.glue Φs hΦs, ?_⟩
  apply AffinePoints.hom_ext
  intro R _ _ ξ
  rw [← Category.assoc, AffinePoints.comp_glue, AffinePoints.comp_glue]
  apply (J.equiv R).injective
  change J.equiv R (ξ ≫ P) = J.equiv R ((J.equiv R).symm _)
  rw [hP R ξ, Equiv.apply_symm_apply, MonObj.comp_pow, Category.comp_id]
  symm
  apply 𝒜.pow_eq_of_wittReduction (hbase R) (hpR R)
  rw [hL]
  simp only [Φr, Equiv.apply_symm_apply]

/-- **The image of `[p]` on `jet(𝒜)` is proper** (draft §2 l.264–267). Let `𝒜` be an abelian
scheme over `O`. The kernel of `𝒜(W₂(R)) → 𝒜(R)` is a vector group killed by `p`, so `[p]` on
`jet(𝒜)` factors through the special fibre `𝒜 ⊗ F̄_p`, which is proper. Hence the
scheme-theoretic image of the jet of `[p]` is proper over `F̄_p`. -/
theorem JetScheme.isProper_image_pow {k : Type} [Field k] {A : SAV.AbVar k}
    {O : ValuationSubring k} {θ : O →+* WittVector p F̄} (𝒜 : A.GoodModel O)
    (J : JetScheme p θ 𝒜.sch) (P : J.sch ⟶ J.sch) (hP : J.IsHom J (𝟙 𝒜.sch ^ p) P) :
    IsProper (P.left.imageι ≫ J.sch.hom) := by
  obtain ⟨r, s, rfl⟩ := J.exists_pow_eq_comp 𝒜 P hP
  have := J.isSeparated
  have := J.locallyOfFiniteType
  have : IsProper (s.left ≫ J.sch.hom) := by rw [Over.w s]; infer_instance
  exact Scheme.Hom.isProper_imageι_comp_of_comp r.left s.left J.sch.hom

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **The Abel map on the good models is a closed immersion** (draft §2 l.3–9: "the good models
are `𝒳, 𝒜` over `O_k`, with the closed immersion denoted again by `ι`"). For `X` of genus
`g ≥ 2`, the map `𝒳 → 𝒜` extending the Abel embedding is a closed immersion: by the Néron
property `𝒜 = Pic⁰(𝒳/O_k)`, so on the special fibre it is the Abel map of `X₀`, a closed
immersion, and a proper morphism that is a closed immersion on fibres is one. -/
theorem GoodModels.isClosedImmersion_abel (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) :
    IsClosedImmersion 𝒢.abel.left := by
  refine GoodModels.isClosedImmersion_abel_of_pos 𝒥 z ?_ 𝒢
  change 2 ≤ (WithBot.unbotD 0 𝒥.J.dim).toNat at hg
  generalize 𝒥.J.dim = d at hg ⊢
  induction d using WithBot.recBotCoe with
  | bot => simp at hg
  | coe n =>
    refine WithBot.coe_pos.mpr (pos_iff_ne_zero.mpr ?_)
    rintro rfl
    simp at hg

/-- **There is no section of the first-jet projection** (draft §2,
`intnorms.tex` l.269–282). A section gives a Frobenius lift modulo `p²` by
`r ↦ r^p + p·δr` in Witt coordinates. Its differential divided by `p` would give a
nonzero map from the Frobenius pullback of the cotangent bundle to the cotangent
bundle, impossible by degrees in genus at least two. Needs further decomposition. -/
theorem JetScheme.no_section (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄} (J : JetScheme p θ 𝒢.curve.sch)
    (s : jetSpecialFibre p θ 𝒢.curve.sch ⟶ J.sch) :
    s ≫ J.specialReduction ≠ 𝟙 _ := by
  sorry

/-- **Descent of a section on a finite cover** (draft §2,
`intnorms.tex` l.259–264 and 284–303). A lift of a finite cover to the first-jet
torsor gives a section on the special fibre. For the separable part, negativity
gives uniqueness on the Galois closure. For the purely inseparable part on the
target side, differentiation gives injectivity on the torsor classes under
successive Frobenius pullbacks. Needs further decomposition. -/
theorem JetScheme.exists_section_of_finite_cover (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄} (J : JetScheme p θ 𝒢.curve.sch)
    (C : SmoothProjCurve F̄) (f : C.toOver ⟶ jetSpecialFibre p θ 𝒢.curve.sch)
    [IsFinite f.left] [Surjective f.left] (s : C.toOver ⟶ J.sch)
    (hs : s ≫ J.specialReduction = f) :
    ∃ t : jetSpecialFibre p θ 𝒢.curve.sch ⟶ J.sch, t ≫ J.specialReduction = 𝟙 _ := by
  sorry

/-- **`jet(𝒳)` contains no complete curve** (draft §2 l.259–310). Let `p` be odd, `k/ℚ_p` finite
unramified, `X/k` of genus `g ≥ 2` with good models `𝒳 → 𝒜` over `O_k`, and `θ : O_k → W(F̄_p)` a
Witt lift. Then every closed subscheme of `jet(𝒳)` that is proper over `F̄_p` is finite over `F̄_p`.

Proof in the draft: `jet(𝒳) → X₀` is a torsor under `F^* T_{X₀^{(p)}}` (l.259–264). It has no
section, since a section would lift Frobenius modulo `p²` (l.269–282), and stays nontrivial on
every finite cover by a smooth connected curve (l.284–303). So a complete curve in `jet(𝒳)` is not
vertical, and its normalization would give a section on a finite cover (l.305–307). A proper
scheme over `F̄_p` without complete curves is finite. Here the affine projection makes the map to the special fibre finite. If it is
surjective, passing to the smooth model of a dominating component gives such a lift. -/
theorem JetScheme.isFinite_of_isProper_curve (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄} (J : JetScheme p θ 𝒢.curve.sch)
    {Z : Scheme} (i : Z ⟶ J.sch.left) [IsClosedImmersion i] [IsProper (i ≫ J.sch.hom)] :
    IsFinite (i ≫ J.sch.hom) := by
  let c := WittVector.constantCoeff.comp θ
  have : IrreducibleSpace (jetSpecialFibre p θ 𝒢.curve.sch).left :=
    specialFibre_irreducible 𝒢.curve c
  have : IsAffineHom J.specialReduction.left := J.isAffineHom_specialReduction
  apply isFinite_of_no_smooth_lift (specialFibre_dim 𝒢.curve c) J.specialReduction i
  intro C f _ _ s hs
  obtain ⟨t, ht⟩ := JetScheme.exists_section_of_finite_cover 𝒥 z hp hk hg 𝒢 J C f s hs
  exact JetScheme.no_section 𝒥 z hp hk hg 𝒢 J t ht

end SectionConjecture.LocalCover
