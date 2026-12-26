import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import SectionConjecture.Standard.ReducedCurveNormalLocus
import SectionConjecture.Standard.ReducedCurvePicZero
import TauCeti.FieldTheory.FunctionField.Basic
import SectionConjecture.Standard.ReducedCurveFiniteHom

/-!
# The normalizations of the components of a reduced curve (N6.3 of the split of S1)

For a reduced proper curve `Y` over an algebraically closed field, the smooth projective curves with
the function fields of the components of `Y` map to `Y`, and are the normalizations of its
components (`ReducedCurve.IsNormalization`). This is the step of N6
(`NormalModel.exists_normalization`, #2237) that takes place over the residue field.

* N6.3a `exists_isFinite_hom`: the generic point of a component extends to a finite morphism from
  the smooth projective curve.
* N6.3b `isOpenImmersion_restrict_of_normal`: over the normal points, a finite morphism that is
  birational onto a component is an open immersion.
* `exists_dense_normal` (proved): the normal points contain a dense open subset.
-/

noncomputable section

namespace SectionConjecture.ReducedCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence IsLocalRing

/-- (N6.3a of the split of S1, #1977.) Let `Y` be a proper scheme over an algebraically closed field
`κ`, `C` a smooth projective curve over `κ` with function field `L` (through the generic point
`ηC`), and `y : Spec L → Y` a monomorphism over `κ`. Then `y` extends to a finite morphism `C → Y`.

Proof. `y` extends to a morphism `ν : C → Y`, since `C` is a smooth curve and `Y` is proper (R.
Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, I, Proposition 6.8). The residue field of
the image `|y|` of `y` is `L`, as `y` is a monomorphism, and `L` is not algebraic over `κ`. So `|y|`
is not a closed point, `ν` is not constant, and a nonconstant morphism from a proper curve is finite
(ibid., II, Proposition 6.8).

openai/math has both steps for morphisms to a proper scheme from a smooth curve with a given
function field: `NumericalDimensionOne.exists_extension_from_functionField_of_smooth_curve` and
`finite_of_proper_dominant_from_smooth_curve`. #2261 puts them in the form needed here, in
`Standard/NormalizationCurve.lean`: `Normalization.exists_hom_of_isProper`, and
`Normalization.isFinite_of_transcendental`, which asks for a function on an open subset of `Y`
with a transcendental value at the generic point of `C`. -/
theorem exists_isFinite_hom {κ : Type} [Field κ] [IsAlgClosed κ] {Y : SchFT κ} [IsProper Y.π]
    {L : Type} [Field L] [Algebra κ L] (hL : TauCeti.IsFunctionField κ L)
    (y : Spec (.of L) ⟶ Y.X) (hy : y ≫ Y.π = Spec.map (CommRingCat.ofHom (algebraMap κ L)))
    (hmono : Mono y) (C : SmoothProjCurve κ) (ηC : SAV.spec κ L ⟶ C.toOver)
    (hηC : Flat ηC.left ∧ Mono ηC.left) :
    ∃ ν : C.toSFT ⟶ Y, IsFinite ν.hom ∧ ηC.left ≫ ν.hom = y := by
  obtain ⟨h, hh, hπ⟩ := Normalization.exists_hom_of_isProper C ηC hηC Y.π y hy
  obtain ⟨_, ⟨U, hU, rfl⟩, hξ, -⟩ := Y.X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (y.base (closedPoint L))) isOpen_univ
  have hUy : ⊤ ≤ y ⁻¹ᵁ U := fun z _ => by
    rwa [Subsingleton.elim (α := PrimeSpectrum L) z (closedPoint L)]
  obtain ⟨t, ht⟩ := ReducedCurveFiniteHom.exists_transcendental_evalAt hL y hU hUy
  subst hh
  exact ⟨⟨h, hπ⟩, Normalization.isFinite_of_transcendental C ηC Y.π h hπ U hUy t ht, rfl⟩

/-- (N6.3b of the split of S1, #1977.) Let `Y` be a locally noetherian scheme, `C` an integral
scheme with generic point `ηC : Spec L → C`, and `ν : C → Y` a finite morphism that is birational
onto an irreducible component of `Y`: `Spec L → C → Y` is a monomorphism, and its image `ξ` is a
generic point of `Y`. Let `U ⊆ Y` be an open subset all of whose points are normal: `𝒪_{Y,x}` is an
integrally closed domain for `x ∈ U`. Then `ν` is an open immersion over `U`.

Proof. The local rings of `U` are domains, so the irreducible components of `U` are disjoint, and
they are open, as `U` is locally noetherian. If `ξ ∉ U`, then `ν⁻¹(U)` is empty. Otherwise `ν` maps
`ν⁻¹(U)` to the component `W` of `U` with generic point `ξ`, an integral normal scheme, and both
have the function field `L`. For an affine open `Spec A ⊆ W`, `ν⁻¹(Spec A) = Spec B` with
`A ⊆ B ⊆ L`, `B` finite over `A`, and `A` integrally closed in `L`. So `A = B`, and `ν⁻¹(U) → W` is
an isomorphism. See Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §4.1.2 and
§4.4, Corollary 4.6.

Searched Mathlib, TauCeti and openai/math. openai/math has the affine statement
(`finiteBirational_app_isIso`) and the one for a normal cover
(`finiteBirational_isIso_of_normal_cover`), in
`AlgebraicGeometry/Divisors/LineBundles/Finite/BirationalCharts.lean`, but not for one component of
a reducible scheme.

This is the main difficulty of N6.3.

Proof: from `isOpen_inter_closure_singleton` and `isIso_morphismRestrict_of_isIntegral`. -/
theorem isOpenImmersion_restrict_of_normal {C Y : Scheme.{0}} [IsIntegral C]
    [IsLocallyNoetherian Y] (ν : C ⟶ Y) [IsFinite ν] {L : Type} [Field L] (ηC : Spec (.of L) ⟶ C)
    (hηC : Flat ηC) (hmono : Mono (ηC ≫ ν))
    (hgen : ∀ z, z ⤳ (ηC ≫ ν).base (closedPoint L) → z = (ηC ≫ ν).base (closedPoint L))
    (U : Y.Opens)
    (hU : ∀ x ∈ U, IsDomain (Y.presheaf.stalk x) ∧ IsIntegrallyClosed (Y.presheaf.stalk x)) :
    IsOpenImmersion (ν ∣_ U) := by
  set ξ := (ηC ≫ ν).base (closedPoint L)
  have hc : ν.base (genericPoint C) = ξ :=
    congrArg ν.base (apply_closedPoint_eq_genericPoint ηC).symm
  -- every point of the image of `ν` is a specialization of `ξ`
  have hspec (x : C) : ξ ⤳ ν.base x := hc ▸ (genericPoint_specializes x).map ν.continuous
  by_cases hξU : ξ ∉ U
  · have : IsEmpty (ν ⁻¹ᵁ U) := ⟨fun x => hξU ((hspec x.1).mem_open U.isOpen x.2)⟩
    infer_instance
  rw [not_not] at hξU
  -- the irreducible component `W` of `U` through `ξ`, an integral scheme
  let W : Y.Opens :=
    ⟨(U : Set Y) ∩ closure {ξ}, isOpen_inter_closure_singleton U (fun x hx => (hU x hx).1) hgen⟩
  have hξW : ξ ∈ W := ⟨hξU, subset_closure rfl⟩
  have : IrreducibleSpace W.toScheme := Subtype.irreducibleSpace
    ⟨⟨ξ, hξW⟩, isIrreducible_singleton.closure.isPreirreducible.open_subset W.isOpen
      Set.inter_subset_right⟩
  have : IsReduced W.toScheme := by
    have (x : W.toScheme) : IsDomain (W.toScheme.presheaf.stalk x) :=
      have := (hU x.1 x.2.1).1
      (W.stalkIso x).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
    exact isReduced_of_isReduced_stalk _
  have : IsIntegral W.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hgW : W.ι.base (genericPoint W.toScheme) = ξ := by
    have : IsGenericPoint (⟨ξ, hξW⟩ : W.toScheme) ⊤ := by
      rw [isGenericPoint_iff_specializes]
      exact fun w => iff_of_true ((subtype_specializes_iff _ _).mpr
        (specializes_iff_mem_closure.mpr w.2.2)) trivial
    exact congrArg Subtype.val ((genericPoint_spec W.toScheme).eq this)
  -- `ν` is birational onto `W`
  have hfield : IsField (Y.presheaf.stalk ξ) := by
    rw [← hgW]
    exact MulEquiv.isField (Field.toIsField W.toScheme.functionField)
      (W.stalkIso _).symm.commRingCatIsoToRingEquiv.toMulEquiv
  have := isIso_stalkMap_genericPoint ν ηC hfield
  have : IsIso (ν ∣_ W) :=
    isIso_morphismRestrict_of_isIntegral ν W (hc.trans hgW.symm) fun x hx => (hU x hx.1).2
  -- `ν⁻¹(U) = ν⁻¹(W)`, so `ν` over `U` is the isomorphism `ν ∣_ W` followed by `W ⊆ U`
  have hpre : ν ⁻¹ᵁ U = ν ⁻¹ᵁ W :=
    le_antisymm (fun x hx => ⟨hx, (hspec x).mem_closure⟩) fun x hx => hx.1
  have key (V : C.Opens) (hV : V = ν ⁻¹ᵁ W) : IsOpenImmersion (V.ι ≫ ν) := by
    subst hV
    rw [← morphismRestrict_ι]
    infer_instance
  have := key _ hpre
  rw [← morphismRestrict_ι] at this
  exact IsOpenImmersion.of_comp _ U.ι

/-- A reduced scheme of finite type over a perfect field is normal on a dense open subset, the
smooth locus. -/
theorem exists_dense_normal {κ : Type} [Field κ] [PerfectField κ] {Y : SchFT κ} [IsReduced Y.X] :
    ∃ U : Y.X.Opens, Dense (U : Set Y.X) ∧ ∀ x ∈ U,
      IsDomain (Y.X.presheaf.stalk x) ∧ IsIntegrallyClosed (Y.X.presheaf.stalk x) := by
  have : LocallyOfFinitePresentation Y.π := inferInstance
  let U := Y.π.smoothLocus
  refine ⟨U, Y.π.dense_smoothLocus_of_perfectField, fun x hx => ?_⟩
  have hsm : Smooth (U.ι ≫ Y.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact U.ι_preimage_self
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := U.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ⟨x, hx⟩) isOpen_univ
  let R := Γ(Spec (.of κ), ⊤)
  let e : κ ≃+* R := (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  have : IsDomain R := e.symm.toMulEquiv.isDomain κ
  have : IsIntegrallyClosed R := .of_equiv e
  have hs := (U.ι ≫ Y.π).smooth_appLE (isAffineOpen_top _) hW le_top
  algebraize [((U.ι ≫ Y.π).appLE ⊤ W le_top).hom]
  let z : W := ⟨⟨x, hx⟩, hxW⟩
  let _ := TopCat.Presheaf.algebra_section_stalk U.toScheme.presheaf z
  have := hW.isLocalization_stalk z
  obtain ⟨h1, h2⟩ := OAI.NumberTheory.Transcendence.Shared.normal_stalk_of_smooth R
    (hW.primeIdealOf z).asIdeal
  let e₁ := (IsLocalization.algEquiv (hW.primeIdealOf z).asIdeal.primeCompl
    (Localization.AtPrime (hW.primeIdealOf z).asIdeal)
    (U.toScheme.presheaf.stalk (z : U.toScheme))).toRingEquiv.trans
      (U.stalkIso z.1).commRingCatIsoToRingEquiv
  exact ⟨e₁.symm.toMulEquiv.isDomain _, .of_equiv e₁⟩

/-- (N6.3 of the split of S1, #1977.) Let `Y` be a reduced proper scheme over an algebraically
closed field `κ`, all of whose irreducible components have dimension `1`. Let `y_v : Spec L_v → Y`
be the generic points of the components, each once, where `L_v` is the function field of the
component, and let `C_v` be a smooth projective curve over `κ` with function field `L_v`. Then `y_v`
extends to a morphism `ν_v : C_v → Y`, and the `ν_v` are the normalizations of the components of
`Y`: they are finite, they cover `Y`, and over a dense open `U ⊆ Y` they are open immersions with
disjoint images.

In the statement, `y_v` is a monomorphism, so `L_v` is the residue field of its image `|y_v|`. The
points `|y_v|` are distinct, no other point specializes to `|y_v|`, and every point of `Y` is a
specialization of some `|y_v|`. That the component has dimension `1` is the condition that `L_v` is
a function field of one variable over `κ`.

Proof. `ν_v` exists and is finite by `exists_isFinite_hom`. Its image is closed and contains
`|y_v|`, so the `ν_v` cover `Y`. Let `U` be the dense open subset of `exists_dense_normal`. Over
`U`, `ν_v` is an open immersion by `isOpenImmersion_restrict_of_normal`. A point of `U` lies on one
component only (`eq_of_specializes_of_isDomain`), so the images are disjoint over `U`. See Q. Liu,
*Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §4.1.2 and §7.5. -/
theorem exists_isNormalization {κ : Type} [Field κ] [IsAlgClosed κ] {Y : SchFT κ} [IsProper Y.π]
    [IsReduced Y.X] {V : Type} [Fintype V] (L : V → Type) [∀ v, Field (L v)] [∀ v, Algebra κ (L v)]
    (hL : ∀ v, TauCeti.IsFunctionField κ (L v)) (y : ∀ v, Spec (.of (L v)) ⟶ Y.X)
    (hy : ∀ v, y v ≫ Y.π = Spec.map (CommRingCat.ofHom (algebraMap κ (L v))))
    (hmono : ∀ v, Mono (y v))
    (hinj : Function.Injective fun v => (y v).base (closedPoint (L v)))
    (hgen : ∀ v z, z ⤳ (y v).base (closedPoint (L v)) → z = (y v).base (closedPoint (L v)))
    (hcov : ∀ z, ∃ v, (y v).base (closedPoint (L v)) ⤳ z)
    (C : V → SmoothProjCurve κ) (ηC : ∀ v, SAV.spec κ (L v) ⟶ (C v).toOver)
    (hηC : ∀ v, Flat (ηC v).left ∧ Mono (ηC v).left) :
    ∃ ν : ∀ v, (C v).toSFT ⟶ Y, IsNormalization ν ∧ ∀ v, (ηC v).left ≫ (ν v).hom = y v := by
  choose ν hfin hν using fun v =>
    exists_isFinite_hom (hL v) (y v) (hy v) (hmono v) (C v) (ηC v) (hηC v)
  have hint (v) : IsIntegral (C v).toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (C v).toOver.hom
  have hpt (v) : (ν v).hom.base ((ηC v).left.base (closedPoint (L v))) =
      (y v).base (closedPoint (L v)) := congrArg (fun f => f.base (closedPoint (L v))) (hν v)
  -- every point of the image of `ν v` is a specialization of `y v`
  have hspec (v) (z : (C v).toSFT.X) :
      (y v).base (closedPoint (L v)) ⤳ (ν v).hom.base z := by
    have := (hηC v).1
    have : Nonempty (SAV.spec κ (L v)).left := inferInstanceAs (Nonempty (PrimeSpectrum (L v)))
    have hdom : IsDominant (ηC v).left := Scheme.Hom.isDominant_of_flat _
    have hrange : Set.range (ηC v).left = {(ηC v).left.base (closedPoint (L v))} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨⟨_, rfl⟩, by
        rintro _ ⟨t, rfl⟩
        exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum (L v)) t _)⟩
    have hz : (ηC v).left.base (closedPoint (L v)) ⤳ z :=
      specializes_iff_mem_closure.mpr (hrange ▸ hdom.denseRange z)
    exact hpt v ▸ hz.map (ν v).hom.continuous
  obtain ⟨U, hUd, hU⟩ := exists_dense_normal (Y := Y)
  have : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.π
  refine ⟨ν, ⟨hfin, fun z => ?_, U, hUd, fun v => ?_, fun v w a b hab ha => ?_⟩, hν⟩
  · obtain ⟨v, hv⟩ := hcov z
    exact ⟨v, hv.mem_closed (ν v).hom.isClosedMap.isClosed_range ⟨_, hpt v⟩⟩
  · have := hfin v
    have : IsIntegral (C v).toSFT.X := hint v
    refine isOpenImmersion_restrict_of_normal (ν v).hom (ηC v).left (hηC v).1 ?_ ?_ U hU
    · exact (hν v).symm ▸ hmono v
    · exact (hν v).symm ▸ hgen v
  · have := (hU _ ha).1
    exact hinj (eq_of_specializes_of_isDomain (hspec v a) (hab ▸ hspec w b) (hgen v) (hgen w))

end SectionConjecture.ReducedCurve
