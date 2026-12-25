import OAI.AlgebraicGeometry.NumericalDimension.FiniteCurveMaps
import OAI.AlgebraicGeometry.NumericalDimension.SmoothParameters
import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.PartI.FreeEtale
import SectionConjecture.Standard.ModelMorphism

/-!
# Covers of curves with free Galois action are finite étale

Let `r : P → X` be the morphism of models of smooth projective curves over `C` with function
fields `B ⊆ N`, where `N/B` is finite Galois and no element `g ≠ 1` of `Gal(N/B)` fixes a place of
`N/C`. This file shows that `r` is finite (`isFinite_of_model`) and étale (`etale_of_free`).

Étaleness is checked on the affine opens `U` of `X`: `Γ(P, r⁻¹ U)` is the integral closure of the
Dedekind domain `Γ(X, U)` in `N`, which is étale by `PartI.etale_integralClosure_of_free_action`
(`etale_of_isIntegrallyClosed_of_free`, `etale_app_of_free`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Pointwise

/-- **Standard result.** Let `A` be a Dedekind domain, not a field, with fraction field `B`, whose
image in `N` contains `C`, and let `N/B` be finite Galois. Suppose no element `g ≠ 1` of
`Gal(N/B)` fixes a nontrivial valuation ring of `N` containing `C`. Then every integrally closed
domain `S` with fraction field `N` that is integral over `A` is étale over `A`.

J.-P. Serre, *Local Fields*, Springer, 1979, Ch. I, §7: the decomposition group of a
prime has order `e f`, so all ramification indices and residue degrees are `1`.

Proof: `S` is the integral closure of `A` in `N` (`IsIntegralClosure.equiv`), which is étale over
`A` by `PartI.etale_integralClosure_of_free_action`. -/
theorem etale_of_isIntegrallyClosed_of_free {C B N A S : Type*} [Field C] [Field B] [Field N]
    [Algebra B N] [Algebra C N] [FiniteDimensional B N] [IsGalois B N]
    [CommRing A] [IsDedekindDomain A] [Algebra A B] [IsFractionRing A B]
    [Algebra A N] [IsScalarTower A B N] (hA : ¬ IsField A)
    (hC : ∀ c : C, ∃ a : A, algebraMap A N a = algebraMap C N c)
    (hfree : ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : C, algebraMap C N c ∈ V) →
      ∀ g : Gal(N/B), g • V = V → g = 1)
    [CommRing S] [IsIntegrallyClosed S] [Algebra A S] [Algebra S N]
    [IsFractionRing S N] [IsScalarTower A S N] [Algebra.IsIntegral A S] :
    Algebra.Etale A S := by
  have := etale_integralClosure_of_free_action (C := C) (B := B) (N := N) (A := A) hA hC hfree
  exact Algebra.Etale.of_equiv (IsIntegralClosure.equiv A (integralClosure A N) N S)

variable {C B N : Type} [Field C] [Field B] [Field N] [Algebra C B] [Algebra C N] [Algebra B N]
  [IsScalarTower C B N]

/-- **Standard result.** The local rings of a smooth projective curve are integrally closed: they
are regular of dimension at most one, so fields or discrete valuation rings. M. F. Atiyah and
I. G. Macdonald, *Introduction to Commutative Algebra*, Prop. 9.2.

Proof: the stalks are regular (TauCeti's `isRegularLocalRing_stalk_of_smooth`), and a regular
local ring of dimension one is a discrete valuation ring
(`TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one`). -/
theorem _root_.SectionConjecture.SmoothProjCurve.isIntegrallyClosed_stalk (X : SmoothProjCurve C)
    (x : X.toOver.left) : IsIntegrallyClosed (X.toOver.left.presheaf.stalk x) := by
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsRegularLocalRing (X.toOver.left.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.toOver.hom x
  have hd : Order.coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le
  rcases hd.lt_or_eq with h | h
  · have : Ring.KrullDimLE 0 (X.toOver.left.presheaf.stalk x) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, Order.lt_one_iff.mp h]
      rfl
    let := (Ring.KrullDimLE.isField_of_isDomain (R := X.toOver.left.presheaf.stalk x)).toField
    infer_instance
  · have : IsDiscreteValuationRing (X.toOver.left.presheaf.stalk x) :=
      TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
        (by rw [ringKrullDim_stalk_eq_coheight, h]; rfl)
    infer_instance

/-- **Standard result.** The morphism of models `r : P → X` of an extension `B ⊆ N` of curve
function fields is finite. R. Hartshorne, *Algebraic Geometry*, Springer, 1977, Ch. II,
Prop. 6.8.

Here `ηX : Spec B → X` is flat, so it lies over the generic point of `X`; flatness of
`ηP : Spec N → P` and the monomorphism conditions aren't needed.

Proof: `r` is proper, since `P` is proper and `X` is separated, and dominant, since `ηP ≫ r` is
`Spec (B → N) ≫ ηX`; so openai/math's
`OAI.NumericalDimensionOne.finite_of_proper_dominant_from_smooth_curve` applies. -/
theorem isFinite_of_model (X P : SmoothProjCurve C) (ηX : SAV.spec C B ⟶ X.toOver)
    (hηX : Flat ηX.left) (ηP : SAV.spec C N ⟶ P.toOver) (r : P.toOver ⟶ X.toOver)
    (hr : ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom C B N) ≫ ηX) : IsFinite r.left := by
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsIntegral P.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton P.toOver.hom
  have : IsLocallyNoetherian P.toOver.left := LocallyOfFiniteType.isLocallyNoetherian P.toOver.hom
  have : CompactSpace P.toOver.left := QuasiCompact.compactSpace_of_compactSpace P.toOver.hom
  have : IsNoetherian P.toOver.left := {}
  have : SmoothOfRelativeDimension 1 P.toOver.hom :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun x ↦ by
      exact_mod_cast (P.toOver.hom.rdim_eq_dim x).trans P.dim_eq_one⟩
  have : Nontrivial X.toOver.left := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := topologicalKrullDim_zero_of_discreteTopology X.toOver.left
    rw [X.dim_eq_one] at this
    exact absurd this (by decide)
  have hr' : ηP.left ≫ r.left = Spec.map (CommRingCat.ofHom (algebraMap B N)) ≫ ηX.left :=
    congr($(hr).left)
  have : Nonempty (SAV.spec C B).left := inferInstanceAs (Nonempty (Spec (.of B)))
  have : Nonempty (SAV.spec C N).left := inferInstanceAs (Nonempty (Spec (.of N)))
  have : IsDominant ηX.left := ηX.left.isDominant_of_flat
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap B N))) :=
    ⟨Function.surjective_to_subsingleton _⟩
  have : IsDominant (ηP.left ≫ r.left) := by
    rw [hr']
    infer_instance
  have : IsDominant r.left := IsDominant.of_comp ηP.left r.left
  have : IsProper (r.left ≫ X.toOver.hom) := by
    rw [Over.w r]
    infer_instance
  have : IsProper r.left := IsProper.of_comp r.left X.toOver.hom
  exact OAI.NumericalDimensionOne.finite_of_proper_dominant_from_smooth_curve P.toOver.hom r.left

/-- **Standard result.** Over an affine open `U` of `X`, the morphism of models `r : P → X` of a
Galois extension `B ⊆ N` with trivial decomposition groups is étale: `Γ(X, U) → Γ(P, r⁻¹ U)` is an
étale ring map. J.-P. Serre, *Local Fields*, Springer, 1979, Ch. I, §7.

Proof: `Γ(X, U)` is a Dedekind domain (openai/math's `dedekind_affine_of_stalks`), not a field
(`affine_not_isField`), with fraction field `B`, and `Γ(P, r⁻¹ U)` is integrally closed, finite
over it, with fraction field `N`; the generic points of `X` and `P` identify the function fields
with `B` and `N` (`SmoothProjCurve.exists_stalk_spec_map`), compatibly with `r` by `hr`. So
`etale_of_isIntegrallyClosed_of_free` applies. -/
theorem etale_app_of_free [FiniteDimensional B N] [IsGalois B N]
    (X P : SmoothProjCurve C) (ηX : SAV.spec C B ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (ηP : SAV.spec C N ⟶ P.toOver) (hηP : Flat ηP.left ∧ Mono ηP.left) (r : P.toOver ⟶ X.toOver)
    (hr : ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom C B N) ≫ ηX) [IsFinite r.left]
    (hfree : ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : C, algebraMap C N c ∈ V) →
      ∀ g : Gal(N/B), g • V = V → g = 1)
    (U : X.toOver.left.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    (r.left.app U).hom.Etale := by
  obtain ⟨_, _⟩ := hηX
  obtain ⟨_, _⟩ := hηP
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsIntegral P.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton P.toOver.hom
  have : IsLocallyNoetherian X.toOver.left := LocallyOfFiniteType.isLocallyNoetherian X.toOver.hom
  have : IsLocallyNoetherian P.toOver.left := LocallyOfFiniteType.isLocallyNoetherian P.toOver.hom
  have : JacobsonSpace X.toOver.left := LocallyOfFiniteType.jacobsonSpace X.toOver.hom
  obtain ⟨uX, huX, huX'⟩ := SmoothProjCurve.exists_stalk_spec_map ηX.left
  obtain ⟨uP, huP, huP'⟩ := SmoothProjCurve.exists_stalk_spec_map ηP.left
  have hr' : ηP.left ≫ r.left = Spec.map (CommRingCat.ofHom (algebraMap B N)) ≫ ηX.left :=
    congr($(hr).left)
  -- The generic point of `P` lies over the generic point of `X`.
  have : Nonempty (SAV.spec C N).left := inferInstanceAs (Nonempty (Spec (.of N)))
  have : IrreducibleSpace (SAV.spec C B).left := inferInstanceAs (IrreducibleSpace (Spec (.of B)))
  have : IrreducibleSpace (SAV.spec C N).left := inferInstanceAs (IrreducibleSpace (Spec (.of N)))
  have : IsDominant ηX.left := ηX.left.isDominant_of_flat
  have : IsDominant ηP.left := ηP.left.isDominant_of_flat
  have hgen : r.left (genericPoint P.toOver.left) = genericPoint X.toOver.left := by
    obtain ⟨t⟩ : Nonempty (Spec (.of N)) := inferInstance
    have h1 : ηP.left t = genericPoint P.toOver.left := by
      rw [Subsingleton.elim t (genericPoint _)]
      exact ηP.left.apply_genericPoint
    rw [← h1, ← Scheme.Hom.comp_apply, hr', Scheme.Hom.comp_apply,
      Subsingleton.elim (Spec.map _ t) (genericPoint _)]
    exact ηX.left.apply_genericPoint
  have hUη : genericPoint X.toOver.left ∈ U :=
    ((genericPoint_spec X.toOver.left).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have : Nonempty (r.left ⁻¹ᵁ U) := ⟨⟨genericPoint _, show r.left _ ∈ U by rwa [hgen]⟩⟩
  have : Nontrivial X.toOver.left := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := topologicalKrullDim_zero_of_discreteTopology X.toOver.left
    rw [X.dim_eq_one] at this
    exact absurd this (by decide)
  -- At the generic point, `r` is `Spec (B → N)`.
  have hsp : r.left (genericPoint P.toOver.left) ⤳ genericPoint X.toOver.left := by rw [hgen]
  have hgsc : X.toOver.left.presheaf.stalkSpecializes hsp ≫
      r.left.stalkMap (genericPoint _) ≫ uP = uX ≫ CommRingCat.ofHom (algebraMap B N) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.toOver.left.fromSpecStalk (genericPoint _))]
    simp only [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk, reassoc_of% huP', huX', hr']
  -- The rings and their maps.
  let A := Γ(X.toOver.left, U)
  let S := Γ(P.toOver.left, r.left ⁻¹ᵁ U)
  let : Algebra A S := (r.left.app U).hom.toAlgebra
  let : Algebra A B := (X.toOver.left.germToFunctionField U ≫ uX).hom.toAlgebra
  let : Algebra S N := (P.toOver.left.germToFunctionField (r.left ⁻¹ᵁ U) ≫ uP).hom.toAlgebra
  let : Algebra A N := ((algebraMap B N).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B N := .of_algebraMap_eq' rfl
  have : IsScalarTower A S N := by
    refine .of_algebraMap_eq' ?_
    have : X.toOver.left.germToFunctionField U ≫ uX ≫ CommRingCat.ofHom (algebraMap B N) =
        r.left.app U ≫ P.toOver.left.germToFunctionField (r.left ⁻¹ᵁ U) ≫ uP := by
      rw [← hgsc, ← Category.assoc, ← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes,
        Category.assoc, ← Category.assoc, Scheme.Hom.germ_stalkMap, Category.assoc]
    exact congr(($this).hom)
  have : IsFractionRing A B := by
    have := functionField_isFractionRing_of_isAffineOpen X.toOver.left U hU
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors A) (AlgEquiv.ofRingEquiv
      (f := RingEquiv.ofBijective uX.hom (isIso_SpecMap_iff.mp huX)) fun _ ↦ rfl)
  have : IsFractionRing S N := by
    have := functionField_isFractionRing_of_isAffineOpen P.toOver.left _ (hU.preimage r.left)
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors S) (AlgEquiv.ofRingEquiv
      (f := RingEquiv.ofBijective uP.hom (isIso_SpecMap_iff.mp huP)) fun _ ↦ rfl)
  have : IsDedekindDomain A := OAI.NumericalDimensionOne.dedekind_affine_of_stalks
    X.isIntegrallyClosed_stalk (fun x ↦ by
      exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le) hU
  have : IsIntegrallyClosed S := OAI.NumericalDimensionOne.integrallyClosed_affine_of_stalks
    P.isIntegrallyClosed_stalk (hU.preimage r.left)
  have : Module.Finite A S := RingHom.finite_algebraMap.mp (r.left.finite_app U hU)
  have hC (c : C) : ∃ a : A, algebraMap A N a = algebraMap C N c := by
    let : X.toOver.left.Over (Spec (.of C)) := ⟨X.toOver.hom⟩
    have hbase : CommRingCat.ofHom (algebraMap C X.toOver.left.functionField) ≫ uX =
        CommRingCat.ofHom (algebraMap C B) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← X.toOver.left.fromSpecStalk_genericPoint_comp_over (k := C),
        ← Category.assoc, huX']
      exact ηX.w
    have hfun := Scheme.baseRingToFunctionField_eq_comp_appLE C X.toOver.left U
    refine ⟨((Scheme.ΓSpecIso (.of C)).inv ≫ (X.toOver.left ↘ Spec (.of C)).appLE ⊤ U le_top) c,
      ?_⟩
    have h1 : X.toOver.left.germToFunctionField U (((Scheme.ΓSpecIso (.of C)).inv ≫
        (X.toOver.left ↘ Spec (.of C)).appLE ⊤ U le_top) c) =
        algebraMap C X.toOver.left.functionField c := by
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField, hfun]
      rfl
    have h2 : uX (algebraMap C X.toOver.left.functionField c) = algebraMap C B c :=
      congr(($hbase).hom c)
    calc algebraMap A N _ = algebraMap B N (uX (X.toOver.left.germToFunctionField U _)) := rfl
      _ = algebraMap B N (algebraMap C B c) := by rw [h1, h2]
      _ = algebraMap C N c := (IsScalarTower.algebraMap_apply C B N c).symm
  exact RingHom.etale_algebraMap.mpr (etale_of_isIntegrallyClosed_of_free
    (OAI.NumericalDimensionOne.affine_not_isField hU) hC hfree)

/-- **Standard result.** The morphism of models `r : P → X` of a finite Galois extension `B ⊆ N`
of curve function fields, in which no element `g ≠ 1` of `Gal(N/B)` fixes a place of `N/C`, is
étale. R. Hartshorne, *Algebraic Geometry*, Springer, 1977, Ch. IV, §2, and J.-P. Serre, *Local
Fields*, Springer, 1979, Ch. I, §7.

Proof: étaleness is checked on the affine opens of `X` (`HasRingHomProperty.iff_exists_appLE`),
where it is `etale_app_of_free`. -/
theorem etale_of_free [FiniteDimensional B N] [IsGalois B N]
    (X P : SmoothProjCurve C) (ηX : SAV.spec C B ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (ηP : SAV.spec C N ⟶ P.toOver) (hηP : Flat ηP.left ∧ Mono ηP.left) (r : P.toOver ⟶ X.toOver)
    (hr : ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom C B N) ≫ ηX) [IsFinite r.left]
    (hfree : ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : C, algebraMap C N c ∈ V) →
      ∀ g : Gal(N/B), g • V = V → g = 1) :
    Etale r.left := by
  have hQ : RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.Etale := by
    intro R S T _ _ _ _ r _ f hf
    refine RingHom.Etale.stableUnderComposition _ _ ?_ hf
    change (algebraMap R S).Etale
    rw [RingHom.etale_iff_formallyUnramified_and_smooth]
    exact ⟨RingHom.FormallyUnramified.holdsForLocalizationAway S r,
      RingHom.Smooth.holdsForLocalizationAway S r⟩
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale) hQ]
  intro x
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (r.left x))
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  refine ⟨⟨U, hU⟩, ⟨r.left ⁻¹ᵁ U, hU.preimage r.left⟩, hxU, le_rfl, ?_⟩
  rw [← Scheme.Hom.app_eq_appLE]
  exact etale_app_of_free X P ηX hηX ηP hηP r hr hfree U hU

end SectionConjecture.Standard
