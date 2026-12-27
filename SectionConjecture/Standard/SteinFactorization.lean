import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.NormalSectionsIn
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.Standard.NormalModelComponents
import SectionConjecture.Standard.NormalizationModel

/-!
# The Stein factorization of a morphism from a normal model

For N1b.3a (#2353, `NormalModel.exists_stein_factorization` in `Standard/NormalModelContract.lean`).
Let `φ : 𝒳 → P` be a morphism over `O` from a normal model of a curve `X` to a projective
`O`-scheme. The factorization is `𝒳 → 𝒴 → P`, with `𝒴` the normalization of `P` in `𝒳` (Mathlib,
`AlgebraicGeometry.Scheme.Hom.normalization`).

* `finite_and_isIntegrallyClosed_of_isProper`: over an affine open `U ⊆ P`, `𝒴` is the spectrum of a
  normal ring, finite over `Γ(P, U)`, since `Γ(𝒳, φ⁻¹ U)` is normal, and finite over `Γ(P, U)` as
  `φ` is proper.
* `isPullback_comp_toNormalization`: if `X → P_K` is finite, the generic fibre of `𝒴` is `X`.
* `isClosed_singleton_of_isAlgebraic`: if the functions on `P` have algebraic values at the generic
  point of `𝒳`, then `φ` maps every point of the special fibre to a closed point.
* `NormalModel.exists_factorization_of_transcendental`: if some function on an open subset of `P`
  has a transcendental value, then `X → P_K` is finite, and `𝒴` is a normal model of `X`.
-/

noncomputable section

namespace SectionConjecture.Normalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section IntegralClosure

variable {A B F : Type} [CommRing A] [CommRing B] [Field F] [Algebra A B] [Algebra A F]
  [Algebra B F] [IsScalarTower A B F]

/-- If `B ⊆ F` is integrally closed in the field `F`, the integral closure of `A` in `B` is an
integrally closed ring. -/
theorem isIntegrallyClosed_integralClosure [IsIntegrallyClosedIn B F] :
    IsIntegrallyClosed (integralClosure A B) := by
  have hc : IsIntegralClosure (integralClosure A B) A F := isIntegralClosure_integralClosure
  have hi : Function.Injective (algebraMap (integralClosure A B) F) := hc.algebraMap_injective
  have : IsDomain (integralClosure A B) := hi.isDomain
  have : FaithfulSMul (integralClosure A B) F := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  let _ : Algebra (FractionRing (integralClosure A B)) F := FractionRing.liftAlgebra _ F
  refine (isIntegrallyClosed_iff (FractionRing (integralClosure A B))).mpr fun {x} hx => ?_
  have hx' : IsIntegral A (algebraMap (FractionRing (integralClosure A B)) F x) :=
    isIntegral_trans (A := integralClosure A B) _ hx.algebraMap
  obtain ⟨y, hy⟩ := hc.isIntegral_iff.mp hx'
  refine ⟨y, (algebraMap (FractionRing (integralClosure A B)) F).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply, hy]

end IntegralClosure

section Schemes

/-- **The normalization commutes with restriction to `V` when it is trivial there.** Let `q : Y → P`
be a morphism and `g : V → P` smooth (such as an open immersion). If the base change `h : X → V` of
`q` is integral, then `X` is the restriction to `V` of the normalization of `P` in `Y`. This is
`isPullback_toNormalization` for `Y` in place of `X`. -/
theorem isPullback_comp_toNormalization {X Y V P : Scheme.{0}} {i : X ⟶ Y} {h : X ⟶ V} {q : Y ⟶ P}
    {g : V ⟶ P} [IsIntegralHom h] [Smooth g] [QuasiCompact q] [QuasiSeparated q]
    (hX : IsPullback i h q g) :
    IsPullback (i ≫ q.toNormalization) h q.fromNormalization g := by
  let e : X ≅ pullback q g := hX.isoPullback
  have he : e.hom ≫ pullback.fst _ _ = i := hX.isoPullback_hom_fst
  have he' : e.hom ≫ pullback.snd _ _ = h := hX.isoPullback_hom_snd
  have : IsIntegralHom (pullback.snd q g) := by
    rw [← (Iso.inv_comp_eq e).mpr he'.symm]
    infer_instance
  let a : X ⟶ pullback q.fromNormalization g :=
    e.hom ≫ (pullback.snd q g).toNormalization ≫ q.normalizationPullback g
  have ha1 : a ≫ pullback.fst _ _ = i ≫ q.toNormalization := by
    simp only [a, Category.assoc, Scheme.Hom.toNormalization_normalizationPullback_fst]
    rw [← Category.assoc, he]
  have ha2 : a ≫ pullback.snd _ _ = h := by
    simp only [a, Category.assoc, Scheme.Hom.normalizationPullback_snd,
      Scheme.Hom.toNormalization_fromNormalization, he']
  exact IsPullback.of_iso_pullback ⟨by simp [hX.w]⟩ (asIso a) ha1 ha2

open OAI.NumberTheory.Transcendence in
/-- The global functions on a proper scheme over a noetherian ring `R` are finite over `R`
(EGA III₁, Théorème 3.2.1; `ModSh.FP.finite_sections`). -/
theorem finite_appTop_of_isProper {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
    (f : X ⟶ Spec (.of R)) [IsProper f] :
    ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.Finite := by
  have hf : f.spSections.Finite := X.𝒪.vb_self.fp.finite_sections f
  have h : ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom =
      X.sectionsEquiv.symm.toRingHom.comp f.spSections := RingHom.ext fun a =>
    ((RingEquiv.symm_apply_eq _).mpr (Scheme.Hom.spSections_eq f a)).symm
  rw [h]
  exact (RingHom.Finite.of_surjective _ X.sectionsEquiv.symm.surjective).comp hf

/-- For `f : X → S` proper, `S` locally noetherian and `U ⊆ S` affine open, `Γ(X, f⁻¹ U)` is finite
over `Γ(S, U)`. -/
theorem finite_app_of_isProper {X S : Scheme.{0}} [IsLocallyNoetherian S] (f : X ⟶ S)
    [IsProper f] {U : S.Opens} (hU : IsAffineOpen U) : (f.app U).hom.Finite := by
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsProper (f ∣_ U) := inferInstance
  have h := finite_appTop_of_isProper (R := Γ(S, U)) (f ∣_ U ≫ hU.isoSpec.hom)
  have e : f.app U = ((Scheme.ΓSpecIso (.of Γ(S, U))).inv ≫ (f ∣_ U ≫ hU.isoSpec.hom).appTop) ≫
      (f ⁻¹ᵁ U).topIso.hom := by
    have h1 : (f ∣_ U ≫ hU.isoSpec.hom).appTop =
        (Scheme.ΓSpecIso (.of Γ(S, U))).hom ≫ f.app U ≫ (f ⁻¹ᵁ U).topIso.inv := by
      rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_appTop,
        ← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
        Category.assoc, Iso.inv_hom_id_assoc, Scheme.Hom.app_eq_appLE]
      rfl
    rw [h1, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e, CommRingCat.hom_comp]
  exact (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2).comp h

/-- For `f : X → S` proper, `X` integral and normal, `S` locally noetherian and `U ⊆ S` affine open,
the integral closure of `Γ(S, U)` in `Γ(X, f⁻¹ U)` is finite over `Γ(S, U)`, and integrally
closed. -/
theorem finite_and_isIntegrallyClosed_of_isProper {X S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsIntegral X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (f : X ⟶ S)
    [IsProper f] {U : S.Opens} (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(S, U) (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U)) ∧
      IsIntegrallyClosed (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U)) := by
  let _ := (f.app U).hom.toAlgebra
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.Finite Γ(S, U) Γ(X, f ⁻¹ᵁ U) := finite_app_of_isProper f hU
  refine ⟨Module.Finite.of_injective (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U)).val.toLinearMap
    Subtype.val_injective, ?_⟩
  rcases isEmpty_or_nonempty (f ⁻¹ᵁ U) with hV | hV
  · have hbot : f ⁻¹ᵁ U = ⊥ := by
      ext z
      exact ⟨fun hz => (hV.false ⟨z, hz⟩).elim, fun hz => hz.elim⟩
    have : Subsingleton Γ(X, f ⁻¹ᵁ U) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hbot)
    have hs : Subsingleton (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U)) := inferInstance
    have : Subsingleton (FractionRing (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U))) := inferInstance
    exact isIntegrallyClosedIn_iff.mpr
      ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have := open OAI.AlgebraicGeometry.Quotients.FiniteDescent.NormalSectionsIn.Construction in
    NormalSections.isIntegrallyClosedIn_functionField hX (f ⁻¹ᵁ U)
  let _ : Algebra Γ(S, U) X.functionField :=
    ((algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField).comp (f.app U).hom).toAlgebra
  have : IsScalarTower Γ(S, U) Γ(X, f ⁻¹ᵁ U) X.functionField := .of_algebraMap_eq fun _ => rfl
  exact isIntegrallyClosed_integralClosure (F := X.functionField)

end Schemes

section Algebra

open Polynomial IsLocalRing

/-- Let `O` be a valuation ring of `K`, `F ⊇ K` a field, `A` an `O`-algebra with a map `e` to `F`
whose values are algebraic over `K`, and `q` a prime ideal of `A` over the maximal ideal of `O` that
contains the kernel of `e`. Then `q` is maximal: a relation of `e a` over `K`, normalized so that
one coefficient is `1`, gives a nontrivial relation of the class of `a` in `A / q` over the residue
field. So `A / q` is integral over this field. -/
theorem isMaximal_of_isAlgebraic {K F A : Type} [Field K] [Field F] [Algebra K F]
    {O : ValuationSubring K} [CommRing A] (f : O →+* A) (e : A →+* F)
    (he : e.comp f = (algebraMap K F).comp (algebraMap O K))
    (halg : ∀ a, IsAlgebraic K (e a)) (q : Ideal A) [q.IsPrime] (hq : q.comap f = maximalIdeal O)
    (hker : ∀ a, e a = 0 → a ∈ q) : q.IsMaximal := by
  let _ := f.toAlgebra
  have : q.LiesOver (maximalIdeal O) := ⟨hq.symm⟩
  let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
  have hint : Algebra.IsIntegral (O ⧸ maximalIdeal O) (A ⧸ q) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hp, hpa⟩ := halg a
    obtain ⟨c, hc, g, ⟨i, hi⟩, rfl⟩ := FundamentalInequality.exists_normalize (V := O) hp
    rw [map_mul, aeval_C, mul_eq_zero, map_eq_zero, or_iff_right hc, aeval_def, eval₂_map, ← he,
      ← hom_eval₂] at hpa
    refine IsAlgebraic.isIntegral ⟨g.map (Ideal.Quotient.mk (maximalIdeal O)), fun h => ?_, ?_⟩
    · have := congrArg (coeff · i) h
      simp [hi] at this
    · rw [aeval_def, eval₂_map]
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hker _ hpa)
      rw [hom_eval₂] at h
      exact h
  exact Ideal.Quotient.maximal_of_isField _
    (isField_of_isIntegral_of_isField' (Field.toIsField (O ⧸ maximalIdeal O)))

end Algebra

section Closed

variable {K F : Type} [Field K] [Field F] [Algebra K F] {O : ValuationSubring K}

/-- Let `Y` be an integral scheme with generic point `x : Spec F → Y`, and `φ : Y → P` a morphism to
a scheme over the valuation ring `O` of `K`. If the values in `F` of all functions on affine open
subsets of `P` are algebraic over `K`, then `φ` maps the points over the closed point of `Spec O`
to closed points of `P`. -/
theorem isClosed_singleton_of_isAlgebraic {Y P : Scheme.{0}} [IsIntegral Y]
    (x : Spec (.of F) ⟶ Y) [Flat x] [Mono x] (φ : Y ⟶ P) (g : P ⟶ Spec (.of O))
    (hx : (x ≫ φ) ≫ g = Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))))
    (halg : ∀ (U : P.Opens) (_ : IsAffineOpen U) (h : ⊤ ≤ (x ≫ φ) ⁻¹ᵁ U) (a : Γ(P, U)),
      IsAlgebraic K (evalAt (x ≫ φ) U h a))
    (y : Y) (hy : g (φ y) = IsLocalRing.closedPoint O) : IsClosed {φ y} := by
  refine closure_eq_iff_isClosed.mp (subset_antisymm (fun z hz => ?_) subset_closure)
  have hyz : φ y ⤳ z := specializes_iff_mem_closure.mpr hz
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (X := P) (U := ⊤) (x := z) trivial
  have hyU : φ y ∈ U := hyz.mem_open U.isOpen hzU
  have : Nonempty (Spec (.of F)) := inferInstanceAs (Nonempty (PrimeSpectrum F))
  have : IsDominant x := Scheme.Hom.isDominant_of_flat x
  have hxU : ⊤ ≤ (x ≫ φ) ⁻¹ᵁ U := fun t _ => by
    obtain ⟨t', ht'⟩ := x.denseRange.exists_mem_open (φ ⁻¹ᵁ U).isOpen ⟨y, hyU⟩
    rwa [Subsingleton.elim t t']
  have : Nonempty (φ ⁻¹ᵁ U) := ⟨⟨y, hyU⟩⟩
  let f : O →+* Γ(P, U) := ((Scheme.ΓSpecIso (.of O)).inv ≫ g.appLE ⊤ U le_top).hom
  have hf : Spec.map (CommRingCat.ofHom f) = hU.fromSpec ≫ g := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top _) hU le_top
    rw [← h, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have hmax : (hU.primeIdealOf ⟨φ y, hyU⟩).asIdeal.IsMaximal := by
    refine isMaximal_of_isAlgebraic f (evalAt (x ≫ φ) U hxU) (RingHom.ext fun a => ?_)
      (halg U hU hxU) _ ?_ fun a ha => ?_
    · have h' : ⊤ ≤ ((x ≫ φ) ≫ g) ⁻¹ᵁ ⊤ := le_top
      refine (evalAt_appLE (x ≫ φ) g le_top hxU h' ((Scheme.ΓSpecIso (.of O)).inv a)).trans ?_
      simp only [hx]
      exact evalAt_specMap _ le_top a
    · refine congrArg PrimeSpectrum.asIdeal (?_ : Spec.map (CommRingCat.ofHom f)
        (hU.primeIdealOf ⟨φ y, hyU⟩) = IsLocalRing.closedPoint O)
      rw [hf]
      exact (congrArg g (hU.fromSpec_primeIdealOf ⟨φ y, hyU⟩)).trans hy
    · obtain ⟨u, hu⟩ := exists_evalAt_eq x
      have ha' : φ.app U a = 0 := Y.germToFunctionField_injective (φ ⁻¹ᵁ U) <| u.injective <| by
        rw [map_zero, map_zero, ← hu (φ ⁻¹ᵁ U) (h := hxU)]
        exact (evalAt_comp x φ U hxU a).symm.trans ha
      by_contra hn
      have h1 : φ y ∈ P.basicOpen a := by
        have h : hU.primeIdealOf ⟨φ y, hyU⟩ ∈ hU.fromSpec ⁻¹ᵁ P.basicOpen a := by
          rw [hU.fromSpec_preimage_basicOpen]
          exact hn
        exact Set.mem_of_eq_of_mem (hU.fromSpec_primeIdealOf ⟨φ y, hyU⟩).symm h
      have h2 : y ∈ φ ⁻¹ᵁ P.basicOpen a := h1
      rw [Scheme.preimage_basicOpen, ha', Scheme.basicOpen_zero] at h2
      exact h2
  have hs : hU.primeIdealOf ⟨φ y, hyU⟩ ⤳ hU.primeIdealOf ⟨z, hzU⟩ := by
    refine hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp ?_
    rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf]
    exact hyz
  have heq := PrimeSpectrum.ext (hmax.eq_of_le (hU.primeIdealOf ⟨z, hzU⟩).isPrime.ne_top
    ((PrimeSpectrum.le_iff_specializes _ _).mpr hs))
  have h := congrArg hU.fromSpec heq
  rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h
  exact h.symm

end Closed

end SectionConjecture.Normalization

namespace SectionConjecture.SmoothProjCurve.NormalModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Normalization

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- The square that makes `X` the generic fibre of `𝒳`. -/
theorem isPullback_generic (𝒳 : X.NormalModel O) :
    IsPullback (𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom (genericInclusion O)) X.toOver.hom
      𝒳.sch.hom (genericInclusion O) := by
  have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  have hw : 𝒳.generic.inv.left ≫ pullback.snd 𝒳.sch.hom (genericInclusion O) = X.toOver.hom :=
    𝒳.generic.inv.w
  refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso 𝒳.generic.inv.left) rfl hw
  rw [Category.assoc, pullback.condition, reassoc_of% hw]

/-- The generic point `Spec F → 𝒳` is a flat monomorphism. -/
theorem flat_and_mono_genericPoint [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) :
    Flat (𝒳.genericPoint η) ∧ Mono (𝒳.genericPoint η) := by
  obtain ⟨_, _⟩ := hη
  have : IsOpenImmersion (genericInclusion O) :=
    open OAI.AlgebraicGeometry.AbelianScheme in
    HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  have : IsOpenImmersion (𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom (genericInclusion O)) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion.{0}) 𝒳.isPullback_generic.flip
      inferInstance
  exact ⟨MorphismProperty.comp_mem @Flat η.left _ ‹_› inferInstance, mono_comp η.left _⟩

/-- **The Stein factorization, when `X → P_K` is not constant.** Let `O` be a discrete valuation
ring, `𝒳` a normal model over `O` of a smooth projective curve `X`, and `φ : 𝒳 → P` a morphism over
`O` to a projective scheme. If the value in `F` of some function on an open subset of `P` is
transcendental over `K`, then `φ` factors as `𝒳 → 𝒴 → P`, where `𝒴` is a normal model of `X`, the
first map is the identity on generic points, and the second is finite. `𝒴` is the normalization of
`P` in `𝒳`. -/
theorem exists_factorization_of_transcendental [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    {P : Scheme.{0}} (g : P ⟶ Spec (.of O)) [IsProjective g] (φ : 𝒳.sch.left ⟶ P)
    (hφ : φ ≫ g = 𝒳.sch.hom) (U : P.Opens) (hU : ⊤ ≤ (𝒳.genericPoint η ≫ φ) ⁻¹ᵁ U) (a : Γ(P, U))
    (ha : Transcendental K (evalAt (𝒳.genericPoint η ≫ φ) U hU a)) :
    ∃ (𝒴 : X.NormalModel O) (c : 𝒳.sch ⟶ 𝒴.sch) (h : 𝒴.sch.left ⟶ P),
      𝒳.genericPoint η ≫ c.left = 𝒴.genericPoint η ∧ IsFinite h ∧ c.left ≫ h = φ := by
  have : IsOpenImmersion (genericInclusion O) :=
    open OAI.AlgebraicGeometry.AbelianScheme in
    HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  have : IsProper g := IsProjective.isProper g
  have : IsProper (φ ≫ g) := hφ ▸ inferInstance
  have : IsProper φ := IsProper.of_comp φ g
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian g
  let i := 𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom (genericInclusion O)
  have hi : IsPullback i X.toOver.hom 𝒳.sch.hom (genericInclusion O) := 𝒳.isPullback_generic
  -- the map of generic fibres is finite
  let h : X.toOver.left ⟶ pullback g (genericInclusion O) :=
    pullback.lift (i ≫ φ) X.toOver.hom (by rw [Category.assoc, hφ, hi.w])
  have hh : h ≫ pullback.snd _ _ = X.toOver.hom := pullback.lift_snd _ _ _
  have hh' : h ≫ pullback.fst _ _ = i ≫ φ := pullback.lift_fst _ _ _
  have hq : (η.left ≫ h) ≫ pullback.fst g (genericInclusion O) = 𝒳.genericPoint η ≫ φ := by
    rw [Category.assoc, hh']
    simp only [genericPoint, i, Category.assoc]
  have hfin : IsFinite h := by
    have h1 : ⊤ ≤ ((η.left ≫ h) ≫ pullback.fst g (genericInclusion O)) ⁻¹ᵁ U := by
      rw [hq]; exact hU
    refine isFinite_of_transcendental X η (pullback.snd g (genericInclusion O)) h hh
      (pullback.fst g (genericInclusion O) ⁻¹ᵁ U) h1
      ((pullback.fst g (genericInclusion O)).app _ a) ?_
    rw [← evalAt_comp (η.left ≫ h) (pullback.fst g (genericInclusion O)) _ h1]
    simp only [hq]
    exact ha
  have hsq : IsPullback i h φ (pullback.fst g (genericInclusion O)) :=
    IsPullback.of_bot (hh ▸ hφ ▸ hi) hh'.symm (IsPullback.of_hasPullback _ _)
  -- the normalization
  have hchart {U : P.Opens} (hU : IsAffineOpen U) := finite_and_isIntegrallyClosed_of_isProper
    (fun x => OAI.NumericalDimensionOne.StalkwiseNormal.integrallyClosed_stalk x) φ hU
  have hcov (x : P) : ∃ U : P.Opens, x ∈ U ∧ IsAffineOpen U := by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := P) (U := ⊤) (x := x) trivial
    exact ⟨U, hxU, hU⟩
  have : IsFinite φ.fromNormalization := isFinite_fromNormalization φ fun x =>
    have ⟨U, hxU, hU⟩ := hcov x
    ⟨U, hxU, hU, (hchart hU).1⟩
  have : OAI.NumericalDimensionOne.StalkwiseNormal φ.normalization :=
    stalkwiseNormal_normalization φ fun x =>
      have ⟨U, hxU, hU⟩ := hcov x
      ⟨U, hxU, hU, (hchart hU).2⟩
  have : IsProjective (φ.fromNormalization ≫ g) := isProjective_comp_of_isFinite _ _
  have : IsProper (φ.fromNormalization ≫ g) := IsProjective.isProper _
  have hw : φ.toNormalization ≫ φ.fromNormalization ≫ g = 𝒳.sch.hom := by
    rw [Scheme.Hom.toNormalization_fromNormalization_assoc, hφ]
  have : IsDominant (𝒳.genericPoint η) := 𝒳.isDominant_genericPoint η hη.1
  have : Flat (φ.fromNormalization ≫ g) :=
    flat_of_isDominant _ (𝒳.genericPoint η ≫ φ.toNormalization)
      ((algebraMap K F).comp (algebraMap O K))
      ((algebraMap K F).injective.comp Subtype.val_injective) (by
        rw [Category.assoc, hw, 𝒳.genericPoint_comp_hom η])
  have hpb : IsPullback (i ≫ φ.toNormalization) X.toOver.hom (φ.fromNormalization ≫ g)
      (genericInclusion O) := hh ▸
    (isPullback_comp_toNormalization hsq).paste_vert (IsPullback.of_hasPullback _ _)
  let 𝒴 : X.NormalModel O :=
    { sch := Over.mk (φ.fromNormalization ≫ g)
      flat := ‹_›
      projective := ‹_›
      proper := ‹_›
      integral := inferInstanceAs (IsIntegral φ.normalization)
      normal := ‹_›
      generic := (Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd).symm }
  refine ⟨𝒴, Over.homMk φ.toNormalization hw, φ.fromNormalization, ?_, ‹_›,
    φ.toNormalization_fromNormalization⟩
  have hgen : 𝒴.genericPoint η = η.left ≫ i ≫ φ.toNormalization :=
    congrArg (η.left ≫ ·) hpb.isoPullback_hom_fst
  rw [hgen]
  simp [genericPoint, i]

end SectionConjecture.SmoothProjCurve.NormalModel
