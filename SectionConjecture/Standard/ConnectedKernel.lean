import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Henselian
import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Standard.IdentityComponent
import OAI.NumberTheory.Transcendence.Deep.RZ.Basic

/-!
# Points of connected and étale kernels under reduction

Let `𝒜` be a good model of an abelian variety `A` over a valuation subring `O` of `k`, let `Ω/k`
be an extension and `W` a valuation subring of `Ω` over `O`. For a homomorphism `φ : 𝒜 → 𝒜'` of
group schemes over `O`, the two halves of the connected–étale sequence behave differently under
the reduction of points `A(Ω) → 𝒜(κ(W))` (`GoodModel.reduction`):

* `Standard.reduction_eq_zero_of_comp_eq_one`: if `O` is henselian and the kernel of `φ` is
  finite and connected, then every point of `A(Ω)` that `φ` kills reduces to zero;
* `Standard.comp_eq_one_of_reduction_eq_zero`: if `φ ≫ ψ = [N]` with `ψ` étale, then every
  `N`-torsion point that reduces to zero is killed by `φ`.

Two general facts about morphisms out of local schemes are used:

* `Standard.eq_of_comp_residue_eq`: two morphisms from the spectrum of a local ring to an
  unramified `Y`-scheme that agree over `Y` and at the closed point are equal;
* `Standard.eq_of_isIso_residueFieldMap`: two points `Spec F → X` over `S` of a field with the
  same image `x` are equal if `κ(f x) → κ(x)` is an isomorphism.

The connected case also uses that a finite scheme over a henselian local ring has an open and
closed neighbourhood of any point of the closed fibre that meets the closed fibre only there
(`Standard.IdentityComponent.exists_isClosed_fibre_eq`).

Draft §4, `splitlocal.tex` l.15–26: with the connected–étale sequence `0 → G⁰ → G → G^ét → 0` of
`G = 𝒜[p^n]`, `[p^n] = ψ ∘ φ` (`AV.exists_etaleFactor_pow`), these show that the points of the
kernel of `φ` are the points of `A[p^n]` that reduce to zero (used in
`PartI/SplitNear/EtaleTower.lean`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace SectionConjecture.Standard

universe u

/-- Two morphisms from the spectrum of a local ring to a scheme unramified over `Y` that agree
over `Y` and at the closed point are equal: the diagonal of an unramified morphism is an open
immersion, and the only open subset of a local scheme that contains the closed point is the whole
scheme. -/
theorem eq_of_comp_residue_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [FormallyUnramified f]
    [LocallyOfFiniteType f] {R : Type u} [CommRing R] [IsLocalRing R]
    (a b : Spec (.of R) ⟶ X) (hab : a ≫ f = b ≫ f)
    (hres : Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ a =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ b) : a = b := by
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have hrg : r ≫ pullback.lift a b hab = (r ≫ a) ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.diagonal_fst,
        Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.diagonal_snd,
        Category.comp_id, hres]
  -- The closed point maps into the open diagonal.
  have hc : pullback.lift a b hab (IsLocalRing.closedPoint R) ∈
      Set.range (pullback.diagonal f) := by
    let s : Spec (.of (IsLocalRing.ResidueField R)) := IsLocalRing.closedPoint _
    have hs : r s = IsLocalRing.closedPoint R :=
      IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
    rw [← hs]
    refine ⟨(r ≫ a) s, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hrg, Scheme.Hom.comp_apply]
  -- So every point does, as every point specializes to the closed point.
  have hU (x : Spec (.of R)) : pullback.lift a b hab x ∈ Set.range (pullback.diagonal f) :=
    ((IsLocalRing.specializes_closedPoint x).map (pullback.lift a b hab).continuous).mem_open
      (pullback.diagonal f).isOpenEmbedding.isOpen_range hc
  have hsub : Set.range (pullback.lift a b hab).base ⊆
      Set.range (pullback.diagonal f).base := by
    rintro _ ⟨x, rfl⟩
    exact hU x
  have hl := IsOpenImmersion.lift_fac (pullback.diagonal f) (pullback.lift a b hab) hsub
  have ha : a = IsOpenImmersion.lift (pullback.diagonal f) (pullback.lift a b hab) hsub := by
    calc a = pullback.lift a b hab ≫ pullback.fst f f := (pullback.lift_fst a b hab).symm
      _ = _ := by
        conv_lhs => rw [← hl]
        rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
  have hb : b = IsOpenImmersion.lift (pullback.diagonal f) (pullback.lift a b hab) hsub := by
    calc b = pullback.lift a b hab ≫ pullback.snd f f := (pullback.lift_snd a b hab).symm
      _ = _ := by
        conv_lhs => rw [← hl]
        rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
  exact ha.trans hb.symm

/-- Two points `Spec F → X` over `S` of a field `F` with the same image `x` are equal if
`κ(f x) → κ(x)` is an isomorphism. -/
theorem eq_of_isIso_residueFieldMap {X S : Scheme.{u}} (f : X ⟶ S) {F : Type u} [Field F]
    (a b : Spec (.of F) ⟶ X) (hab : a ≫ f = b ≫ f) (s : Spec (.of F)) (hpt : a s = b s)
    [IsIso (f.residueFieldMap (a s))] : a = b := by
  obtain ⟨⟨x, α⟩, rfl⟩ := (Scheme.SpecToEquivOfField F X).symm.surjective a
  obtain ⟨⟨y, β⟩, rfl⟩ := (Scheme.SpecToEquivOfField F X).symm.surjective b
  have hx : ((Scheme.SpecToEquivOfField F X).symm ⟨x, α⟩) s = x := by
    rw [Scheme.SpecToEquivOfField_symm_apply, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  have hy : ((Scheme.SpecToEquivOfField F X).symm ⟨y, β⟩) s = y := by
    rw [Scheme.SpecToEquivOfField_symm_apply, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  have : IsIso (f.residueFieldMap x) := by
    rw [← hx]
    infer_instance
  obtain rfl : x = y := hx.symm.trans (hpt.trans hy)
  rw [Scheme.SpecToEquivOfField_symm_apply, Scheme.SpecToEquivOfField_symm_apply] at hab ⊢
  rw [Category.assoc, Category.assoc,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc,
    ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at hab
  have h := (Scheme.SpecToEquivOfField F S).symm.injective
    (a₁ := ⟨f x, f.residueFieldMap x ≫ α⟩) (a₂ := ⟨f x, f.residueFieldMap x ≫ β⟩) hab
  have h2 : f.residueFieldMap x ≫ α = f.residueFieldMap x ≫ β := eq_of_heq (Sigma.mk.inj h).2
  rw [cancel_epi] at h2
  rw [h2]

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  (hW : W.comap (algebraMap k Ω) = O)

open MonoidalCategory CartesianMonoidalCategory in
/-- **Standard result.** (Points of a connected kernel reduce to zero.) Let `O` be a henselian
valuation ring and `φ : 𝒜 → 𝒜'` a finite homomorphism of group schemes over `O`, with `𝒜'`
separated and with connected kernel `K`. If `φ` kills a point `t ∈ A(Ω)`, then `t` reduces to
zero in `𝒜(κ(W))`.

As a base change of `φ`, `K = Spec B` is finite over `O`. A finite algebra over a henselian
local ring is a product of local rings (Stacks Project, Lemma 10.153.3, Tag 04GG), so `B` is
local, as `K` is connected. The unit section `B → O` shows that the residue field of `B` is the
residue field of `O`. Hence `K` has only one `κ(W)`-point over `O`: the reduction of the unit.
Since `𝒜'` is separated, the extension of `t` over `W` (valuative criterion) is a `W`-point of
`K`, so its reduction is the unit. This is the connected part of the connected–étale sequence:
J. Tate, *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966), Springer 1967,
§1.4.

Searched Mathlib, TauCeti and openai/math. None of them has the reduction of points of a
connected finite group scheme. -/
theorem reduction_eq_zero_of_comp_eq_one [HenselianLocalRing O] {𝒜' : Over (Spec (.of O))}
    [GrpObj 𝒜'] [IsSeparated 𝒜'.hom] (φ : 𝒜.sch ⟶ 𝒜') [IsMonHom φ] [IsFinite φ.left]
    (hφ : ConnectedSpace (pullback φ η[𝒜']).left)
    (t : A.Point Ω) (ht : Additive.toMul (𝒜.genericPoint t) ≫ φ = 1) :
    𝒜.reduction hW t = 0 := by
  -- The extension `x` of `t` over `W`.
  set x := (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint t) with hx
  have hgen : 𝒜.genericPoint t = 𝒜.integralPointEquiv hW x := by
    rw [hx, AddEquiv.apply_symm_apply]
  -- `φ ∘ x` is the unit, by the uniqueness of extensions over `W`, as `𝒜'` is separated.
  have hy : Additive.toMul x ≫ φ = 1 := by
    have hu : ValuativeCriterion.Uniqueness 𝒜'.hom := IsSeparated.valuativeCriterion 𝒜'.hom
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫
        Spec.map (CommRingCat.ofHom (integralMap hW)) =
        Spec.map (CommRingCat.ofHom ((algebraMap k Ω).comp (algebraMap O k))) := by
      rw [← Spec.map_comp]
      rfl
    let one' : specOver ((algebraMap k Ω).comp (algebraMap O k)) ⟶ 𝒜' := 1
    let sq : ValuativeCommSq 𝒜'.hom :=
      { R := W
        K := Ω
        i₁ := one'.left
        i₂ := Spec.map (CommRingCat.ofHom (integralMap hW))
        commSq := ⟨(Over.w one').trans hcomp.symm⟩ }
    let lift (z : specOver (integralMap hW) ⟶ 𝒜')
        (hz : specOverMap (algebraMap W Ω) (algebraMap_comp_integralMap hW) ≫ z = one') :
        sq.commSq.LiftStruct :=
      { l := z.left
        fac_left := congrArg CommaMorphism.left hz
        fac_right := Over.w z }
    have h1 : specOverMap (algebraMap W Ω) (algebraMap_comp_integralMap hW) ≫
        (Additive.toMul x ≫ φ) = one' := by
      rw [← Category.assoc]
      change Additive.toMul (𝒜.integralPointEquiv hW x) ≫ φ = 1
      rw [← hgen, ht]
    have h2 : specOverMap (algebraMap W Ω) (algebraMap_comp_integralMap hW) ≫
        (1 : _ ⟶ 𝒜') = one' := MonObj.comp_one _
    have e := @Subsingleton.elim _ (hu sq) (lift _ h1) (lift _ h2)
    exact Over.OverMorphism.ext (congrArg CommSq.LiftStruct.l e)
  -- So `x` is a `W`-point of the kernel `K` of `φ`, which has the unit section `eK`.
  have hxK : Additive.toMul x ≫ φ = toUnit _ ≫ η[𝒜'] := by
    rw [hy, Hom.one_def]
  let xK : specOver (integralMap hW) ⟶ pullback φ η[𝒜'] :=
    pullback.lift (Additive.toMul x) (toUnit _) hxK
  let eK : 𝟙_ (Over (Spec (.of O))) ⟶ pullback φ η[𝒜'] :=
    pullback.lift η[𝒜.sch] (𝟙 _) (by rw [IsMonHom.one_hom, Category.id_comp])
  have heK : eK.left ≫ (pullback φ η[𝒜']).hom = 𝟙 _ := Over.w eK
  -- `K` is finite over `O`, and has only one point over the closed point.
  have hq := (Over.forget _).map_isPullback (IsPullback.of_hasPullback φ η[𝒜'])
  have : IsFinite (pullback.snd φ η[𝒜']).left :=
    MorphismProperty.of_isPullback (P := @IsFinite) hq ‹_›
  have : IsFinite (pullback φ η[𝒜']).hom := by
    rw [← Over.w (pullback.snd φ η[𝒜'])]
    exact inferInstanceAs (IsFinite ((pullback.snd φ η[𝒜']).left ≫ 𝟙 _))
  let s₀ : Spec (.of O) := IsLocalRing.closedPoint O
  have hx₀ : (pullback φ η[𝒜']).hom (eK.left s₀) = s₀ := by
    rw [← Scheme.Hom.comp_apply, heK]
    rfl
  obtain ⟨U, hUc, hx₀U, hU⟩ := IdentityComponent.exists_isClosed_fibre_eq _ _ hx₀
  have hUtop : (U : Set (pullback φ η[𝒜']).left) = Set.univ :=
    (isClopen_iff.mp ⟨hUc, U.isOpen⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_, hx₀U⟩)
  have hK (z : (pullback φ η[𝒜']).left) (hz : (pullback φ η[𝒜']).hom z = s₀) :
      z = eK.left s₀ :=
    hU z (by rw [← SetLike.mem_coe, hUtop]; trivial) hz
  -- The two `κ(W)`-points of `K`: the reduction of `x`, and that of the unit.
  let r := specOverMap (IsLocalRing.residue W) (rfl : _ = residueMap hW)
  let a := (r ≫ xK).left
  let b := (r ≫ toUnit _ ≫ eK).left
  have : IsLocalHom (integralMap hW) :=
    (OAI.NumberTheory.Transcendence.RZ.local_iff (algebraMap k Ω) (integralMap hW)
      (fun _ => rfl)).mpr hW
  let sκ : Spec (.of (IsLocalRing.ResidueField W)) := IsLocalRing.closedPoint _
  have hsκ : Spec.map (CommRingCat.ofHom (residueMap hW)) sκ = s₀ :=
    IsLocalRing.comap_closedPoint (residueMap hW)
  have ha : a sκ = eK.left s₀ := by
    refine hK _ ?_
    rw [← Scheme.Hom.comp_apply, ← hsκ]
    exact congrArg (fun g : Spec (.of (IsLocalRing.ResidueField W)) ⟶ Spec (.of O) => g sκ)
      (Over.w (r ≫ xK))
  have hb : b sκ = eK.left s₀ := by
    refine hK _ ?_
    rw [← Scheme.Hom.comp_apply, ← hsκ]
    exact congrArg (fun g : Spec (.of (IsLocalRing.ResidueField W)) ⟶ Spec (.of O) => g sκ)
      (Over.w (r ≫ toUnit _ ≫ eK))
  have : IsIso ((pullback φ η[𝒜']).hom.residueFieldMap (a sκ)) := by
    rw [ha]
    exact IdentityComponent.isIso_residueFieldMap_of_section _ eK.left heK s₀
  have key : a = b := eq_of_isIso_residueFieldMap _ a b
    ((Over.w (r ≫ xK)).trans (Over.w (r ≫ toUnit _ ≫ eK)).symm) sκ (ha.trans hb.symm)
  -- Hence the reduction of `x` is the unit.
  have hr : r ≫ Additive.toMul x = 1 := by
    have e := congrArg (· ≫ pullback.fst φ η[𝒜'])
      (Over.OverMorphism.ext key : r ≫ xK = r ≫ toUnit _ ≫ eK)
    simp only [Category.assoc, xK, eK, pullback.lift_fst] at e
    rw [e, Hom.one_def, ← Category.assoc, toUnit_unique (r ≫ toUnit _) (toUnit _)]
  change Additive.ofMul (r ≫ Additive.toMul x) = 0
  rw [hr]
  rfl

/-- **Standard result.** (Points of an étale kernel are determined by their reduction.) Let
`φ : 𝒜 → 𝒜'` and `ψ : 𝒜' → 𝒜` be homomorphisms of group schemes over `O` with `ψ` étale and
`φ ≫ ψ = [N]`. If `t ∈ A(Ω)` is an `N`-torsion point that reduces to zero in `𝒜(κ(W))`, then
`φ` kills `t`.

The extension `x` of `t` over `W` (valuative criterion) is killed by `[N]`, so `φ ∘ x` is a
`W`-point of the kernel `E` of `ψ`, which is étale over `O`. Its reduction is `φ` of the reduction
of `x`, the unit. The diagonal of the unramified morphism `E → Spec O` is an open immersion
(Stacks Project, Lemma 29.35.13), so the locus where `φ ∘ x` and the unit section agree is an open
subset of `Spec W`. It contains the closed point, so it is all of the local scheme `Spec W`, and
`φ ∘ x` is the unit. Compare SGA 1, Exposé I, Corollaire 5.3: two sections of an unramified
separated scheme over a connected base that agree at one point are equal. This is the étale part
of the connected–étale sequence: J. Tate, *p-divisible groups*, in Proc. Conf. Local Fields
(Driebergen, 1966), Springer 1967, §1.4.

Searched Mathlib, TauCeti and openai/math. Mathlib has that unramified morphisms locally of finite
type have open diagonal (`FormallyUnramified.isOpenImmersion_diagonal`), but none of them has
this statement about the reduction of points. -/
theorem comp_eq_one_of_reduction_eq_zero {𝒜' : Over (Spec (.of O))} [GrpObj 𝒜']
    (φ : 𝒜.sch ⟶ 𝒜') (ψ : 𝒜' ⟶ 𝒜.sch) [IsMonHom φ] [IsMonHom ψ] [Etale ψ.left] {N : ℕ}
    (h : φ ≫ ψ = 𝟙 𝒜.sch ^ N) (t : A.Point Ω) (htN : N • t = 0)
    (ht : 𝒜.reduction hW t = 0) : Additive.toMul (𝒜.genericPoint t) ≫ φ = 1 := by
  -- The extension `x` of `t` over `W`.
  set x := (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint t) with hx
  have hgen : 𝒜.genericPoint t = 𝒜.integralPointEquiv hW x := by
    rw [hx, AddEquiv.apply_symm_apply]
  have hNx : N • x = 0 := by
    rw [hx, ← map_nsmul, ← map_nsmul, htN, map_zero, map_zero]
  -- The reduction of `x` is the unit.
  have hr : specOverMap (IsLocalRing.residue W) (rfl : _ = residueMap hW) ≫ Additive.toMul x = 1 :=
    congrArg Additive.toMul ht
  -- `φ ∘ x` agrees with the unit over `𝒜` and at the closed point, so it is the unit.
  have hy : Additive.toMul x ≫ φ = 1 := by
    apply Over.OverMorphism.ext
    refine eq_of_comp_residue_eq ψ.left _ _ ?_ ?_
    · have e : (Additive.toMul x ≫ φ) ≫ ψ = (1 : _ ⟶ 𝒜') ≫ ψ := by
        calc (Additive.toMul x ≫ φ) ≫ ψ = Additive.toMul x ≫ 𝟙 𝒜.sch ^ N := by
              rw [Category.assoc, h]
          _ = Additive.toMul x ^ N := by rw [MonObj.comp_pow, Category.comp_id]
          _ = Additive.toMul (N • x) := (toMul_nsmul N x).symm
          _ = 1 := by rw [hNx]; rfl
          _ = (1 : _ ⟶ 𝒜') ≫ ψ := (MonObj.one_comp ψ).symm
      exact congrArg CommaMorphism.left e
    · have e : specOverMap (IsLocalRing.residue W) (rfl : _ = residueMap hW) ≫
          Additive.toMul x ≫ φ =
          specOverMap (IsLocalRing.residue W) (rfl : _ = residueMap hW) ≫ (1 : _ ⟶ 𝒜') := by
        rw [← Category.assoc, hr, MonObj.one_comp, MonObj.comp_one]
      exact congrArg CommaMorphism.left e
  rw [hgen]
  change (specOverMap (algebraMap W Ω) (algebraMap_comp_integralMap hW) ≫ Additive.toMul x) ≫ φ = 1
  rw [Category.assoc, hy, MonObj.comp_one]

end SectionConjecture.Standard
