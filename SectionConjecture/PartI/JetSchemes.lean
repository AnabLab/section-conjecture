import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.Defect
import SectionConjecture.Foundations.AffinePoints
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import SectionConjecture.Foundations.ImageProper
import SectionConjecture.AbelianVarieties.WittTwoPoints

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

/-- The ring map `W₂(R) → W₂(R')` induced by a ring map `R → R'`. -/
def truncatedWittMap {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') :
    TruncatedWittVector p 2 R →+* TruncatedWittVector p 2 R' :=
  (WittVector.truncate 2).liftOfSurjective (WittVector.truncate_surjective p 2 R)
    ⟨(WittVector.truncate 2).comp (WittVector.map φ), fun x hx ↦ by
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, hx i hi, map_zero]⟩

theorem truncatedWittMap_truncate {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (x : WittVector p R) :
    truncatedWittMap p φ (WittVector.truncate 2 x) = WittVector.truncate 2 (WittVector.map φ x) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ x

variable {O : Type} [CommRing O]

/-- The structure map `O → W(F̄_p) → W(R) → W₂(R)` of `W₂(R)`-points, for an `F̄_p`-algebra `R` and
a ring map `θ : O → W(F̄_p)`. -/
def wittBase (θ : O →+* WittVector p F̄) (R : Type) [CommRing R] [Algebra F̄ R] :
    O →+* TruncatedWittVector p 2 R :=
  (WittVector.truncate 2).comp ((WittVector.map (algebraMap F̄ R)).comp θ)

theorem truncatedWittMap_comp_wittBase (θ : O →+* WittVector p F̄) {R R' : Type} [CommRing R]
    [Algebra F̄ R] [CommRing R'] [Algebra F̄ R'] (φ : R →ₐ[F̄] R') :
    (truncatedWittMap p φ.toRingHom).comp (wittBase p θ R) = wittBase p θ R' := by
  ext c
  simp only [wittBase, RingHom.comp_apply, truncatedWittMap_truncate]
  congr 1
  ext n
  simp [WittVector.map_coeff]

/-- **The first-jet scheme** of `𝒵` over `O` (draft §2 l.237–249): an `F̄_p`-scheme `jet(𝒵)`
with bijections `jet(𝒵)(R) ≃ 𝒵(W₂(R))` for `F̄_p`-algebras `R`, natural in `R`. Here `W₂(R)` is
an `O`-algebra through `θ : O → W(F̄_p)`. -/
structure JetScheme (θ : O →+* WittVector p F̄) (𝒵 : Over (Spec (.of O))) where
  /-- The scheme `jet(𝒵)` over `F̄_p`. -/
  sch : Over (Spec (.of F̄))
  /-- `jet(𝒵)(R) ≃ 𝒵(W₂(R))`. -/
  equiv (R : Type) [CommRing R] [Algebra F̄ R] :
    (specOver (algebraMap F̄ R) ⟶ sch) ≃ (specOver (wittBase p θ R) ⟶ 𝒵)
  /-- The bijections are natural in the `F̄_p`-algebra `R`. -/
  equiv_naturality {R R' : Type} [CommRing R] [Algebra F̄ R] [CommRing R'] [Algebra F̄ R']
    (φ : R →ₐ[F̄] R') (ξ : specOver (algebraMap F̄ R) ⟶ sch) :
    equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫ ξ) =
      specOverMap (truncatedWittMap p φ.toRingHom) (truncatedWittMap_comp_wittBase p θ φ) ≫
        equiv R ξ

variable {p}

/-- `g : jet(𝒵) → jet(𝒵')` is the jet of `f : 𝒵 → 𝒵'`: on `R`-points it is `f` on
`W₂(R)`-points. -/
def JetScheme.IsHom {θ : O →+* WittVector p F̄} {𝒵 𝒵' : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) (J' : JetScheme p θ 𝒵') (f : 𝒵 ⟶ 𝒵') (g : J.sch ⟶ J'.sch) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra F̄ R] (ξ : specOver (algebraMap F̄ R) ⟶ J.sch),
    J'.equiv R (ξ ≫ g) = J.equiv R ξ ≫ f

/-- **Jets of morphisms** (draft §2 l.237–249: `jet` is a functor). Every morphism `f : 𝒵 → 𝒵'`
over `O` has a jet `jet(𝒵) → jet(𝒵')` over `F̄_p`. It is the morphism that the natural map
`𝒵(W₂(R)) → 𝒵'(W₂(R))` defines by the Yoneda lemma, as a scheme is determined by its points
with values in rings. -/
theorem JetScheme.exists_isHom {θ : O →+* WittVector p F̄} {𝒵 𝒵' : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) (J' : JetScheme p θ 𝒵') (f : 𝒵 ⟶ 𝒵') :
    ∃ g : J.sch ⟶ J'.sch, J.IsHom J' f g := by
  let Φ (R : Type) [CommRing R] [Algebra F̄ R] (ξ : SAV.spec F̄ R ⟶ J.sch) :
      SAV.spec F̄ R ⟶ J'.sch :=
    (J'.equiv R).symm (J.equiv R ξ ≫ f)
  have hΦ : AffinePoints.IsNat Φ := by
    apply AffinePoints.isNat_of_specMap
    intro R R' _ _ _ _ φ ξ
    apply (J'.equiv R').injective
    change J'.equiv R' ((J'.equiv R').symm
        (J.equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫ ξ) ≫ f)) =
      J'.equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫
        (J'.equiv R).symm (J.equiv R ξ ≫ f))
    rw [Equiv.apply_symm_apply, J.equiv_naturality, J'.equiv_naturality,
      Equiv.apply_symm_apply, Category.assoc]
  refine ⟨AffinePoints.glue Φ hΦ, ?_⟩
  intro R _ _ ξ
  rw [show ξ ≫ AffinePoints.glue Φ hΦ = Φ R ξ from AffinePoints.comp_glue Φ hΦ R ξ]
  exact (J'.equiv R).apply_symm_apply _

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
      exact congrArg (fun γ : R →ₐ[k] T ↦ Spec.map (CommRingCat.ofHom γ.toRingHom)) hψ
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

/-- **Jets are separated** (Bertapelle–González-Avilés, *The Greenberg functor revisited*,
Eur. J. Math. 4 (2018), arXiv:1311.0051, Prop. 11.3(iii); Greenberg, *Schemata over local rings*,
Ann. of Math. 73 (1961)). If `𝒵` is separated over `O`, then `jet(𝒵)` is separated over `F̄_p`:
by Yoneda `jet(𝒵)` is the Greenberg realization (loc. cit. Prop.-Def. 7.10) over `W₂(F̄_p)` of the
base change of `𝒵` along `O → W(F̄_p) → W₂(F̄_p)`, and the Greenberg functor preserves fibre
products and closed immersions, hence the diagonal being a closed immersion. Searched Mathlib,
TauCeti and OAI: no Greenberg functor or arithmetic jet space. -/
theorem JetScheme.isSeparated {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) [IsSeparated 𝒵.hom] : IsSeparated J.sch.hom := by
  sorry

/-- **Jets are locally of finite type** (Bertapelle–González-Avilés, *The Greenberg functor
revisited*, Eur. J. Math. 4 (2018), arXiv:1311.0051, Prop.-Def. 7.10 and Prop. 11.3(iv);
Greenberg, *Schemata over local rings*, Ann. of Math. 73 (1961)). If `𝒵` is locally of finite
type over `O`, then so is `jet(𝒵)` over `F̄_p`: on an affine chart `O[x₁, …, xₙ]/(fⱼ)` it is
`F̄_p[x₁₀, x₁₁, …, xₙ₀, xₙ₁]` modulo the two Witt components of each `fⱼ` (draft §2 l.244–246).
Searched Mathlib, TauCeti and OAI: no Greenberg functor or arithmetic jet space. -/
theorem JetScheme.locallyOfFiniteType {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) [LocallyOfFiniteType 𝒵.hom] : LocallyOfFiniteType J.sch.hom := by
  sorry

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
  sorry

/-- **`jet(𝒳)` contains no complete curve** (draft §2 l.259–310). Let `p` be odd, `k/ℚ_p` finite
unramified, `X/k` of genus `g ≥ 2` with good models `𝒳 → 𝒜` over `O_k`, and `θ : O_k → W(F̄_p)` a
Witt lift. Then every closed subscheme of `jet(𝒳)` that is proper over `F̄_p` is finite over `F̄_p`.

Proof in the draft: `jet(𝒳) → X₀` is a torsor under `F^* T_{X₀^{(p)}}` (l.259–264). It has no
section, since a section would lift Frobenius modulo `p²` (l.269–282), and stays nontrivial on
every finite cover by a smooth connected curve (l.284–303). So a complete curve in `jet(𝒳)` is not
vertical, and its normalization would give a section on a finite cover (l.305–307). A proper
scheme over `F̄_p` without complete curves is finite. Needs further decomposition: the torsor
structure, the absence of sections on finite covers, and the passage to complete curves. -/
theorem JetScheme.isFinite_of_isProper_curve (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄} (J : JetScheme p θ 𝒢.curve.sch)
    {Z : Scheme} (i : Z ⟶ J.sch.left) [IsClosedImmersion i] [IsProper (i ≫ J.sch.hom)] :
    IsFinite (i ≫ J.sch.hom) := by
  sorry

end SectionConjecture.LocalCover
