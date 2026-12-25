import SectionConjecture.Curves.LineInertia
import SectionConjecture.Standard.PuncturedLineBaseChangeAux

/-!
# Finite Galois covers of a punctured projective line under base change of the constant field

Let `k₀ ⊆ K` be algebraically closed fields of characteristic zero, `T₀ ≅ k₀(t)` and
`T = K · T₀ ≅ K(t)`. A finite Galois extension of `T₀` unramified outside a finite set of places
`S₀` gives, by base change, one of `T` with the same group, unramified outside the `#S₀` places
above `S₀` (`exists_baseChange_punctured_line`). Conversely an extension of `T` unramified
outside a finite set `S` of places defined over `k₀` descends to `T₀`
(`exists_descent_punctured_line`). Both say that `π₁(ℙ¹_K ∖ S) → π₁(ℙ¹_{k₀} ∖ S₀)` is an
isomorphism.

The rest of the file prepares the Lefschetz principle: a finite subset of an algebraically closed
field of characteristic zero lies in a countable algebraically closed subfield
(`exists_countable_isAlgClosed_subfield`), which embeds into `ℂ`
(`nonempty_ringHom_complex_of_countable`).
-/

noncomputable section

namespace SectionConjecture.Standard

open Polynomial
open scoped IntermediateField

/-- **Standard result.** Base change of a finite Galois cover of a punctured projective line along
an extension of algebraically closed fields. Let `k₀ ⊆ K` be algebraically closed fields of
characteristic zero, `T₀ ≅ k₀(t)` and `T ≅ K(t)` with `T` generated over `K` by `T₀`. Let `E₀`
be a finite Galois extension of `T₀` unramified outside a finite set `S₀` of places. Then some
finite Galois extension `E` of `T` (the compositum `T · E₀`) has the same Galois group and is
unramified outside a set of `#S₀` places (the places above `S₀`).

Geometrically: `E₀` is the function field of a connected finite Galois étale cover `Y₀` of
`U₀ = ℙ¹_{k₀} ∖ S₀`. Its base change to `K` is finite étale over `U = ℙ¹_K ∖ S₀`, with the same
group of deck transformations, and it is connected because connectedness is preserved under base
change between algebraically closed fields: A. Grothendieck, *EGA IV₂*, Publ. Math. IHÉS 24
(1965), Prop. 4.5.1. Equivalently `π₁(U) → π₁(U₀)` is surjective: A. Landesman, *Invariance of
the tame fundamental group under base change between algebraically closed fields*, Essent.
Number Theory 3 (2024), 1–18, Lemma 2.3; SGA 1 (A. Grothendieck, *Revêtements étales et groupe
fondamental*, LNM 224, 1971), Exp. XIII, Prop. 4.6 with `Y = Spec K`. Each place of
`k₀(t)/k₀` is a point of `ℙ¹(k₀)` and has exactly one place of `K(t)/K` above it.

Searched Mathlib, openai/math, TauCeti, belyi and pi1. pi1 proves the Galois-group and
ramification-index statements for integral closures of `k₀[t]` (`AffOrbicurve.res`,
`AffOrbicurve.ramificationIdx_bc`, `AffOrbicurve.exists_comap_bc_eq` in
`Pi1/Orbicurve/BaseChange.lean`), which is not built in this project; the comparison with
inertia at valuation subrings of an algebraic closure is missing. This result needs further
decomposition. -/
theorem exists_baseChange_punctured_line (k₀ K T₀ T M₀ M : Type) [Field k₀] [Field K]
    [Field T₀] [Field T] [Field M₀] [Field M] [IsAlgClosed k₀] [IsAlgClosed K] [CharZero k₀]
    [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T] [Algebra k₀ T]
    [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T] [Algebra T₀ M₀] [IsAlgClosure T₀ M₀]
    [Algebra T M] [IsAlgClosure T M]
    (hT₀ : Nonempty (T₀ ≃ₐ[k₀] RatFunc k₀)) (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap T₀ T)) = ⊤)
    (S₀ : Set (Place k₀ T₀)) (hS₀ : S₀.Finite)
    (E₀ : IntermediateField T₀ M₀) [FiniteDimensional T₀ E₀] [IsGalois T₀ E₀]
    (hE₀ : inertiaSetOverPlaces M₀ S₀ᶜ ⊆ E₀.fixingSubgroup) :
    ∃ (S : Set (Place K T)) (E : IntermediateField T M), S.Finite ∧ S.ncard = S₀.ncard ∧
      FiniteDimensional T E ∧ IsGalois T E ∧ inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup ∧
      Nonempty (Gal(E / T) ≃* Gal(E₀ / T₀)) := by
  classical
  let : Algebra T₀ M := ((algebraMap T M).comp (algebraMap T₀ T)).toAlgebra
  have : IsScalarTower T₀ T M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed T
  have : Algebra.IsAlgebraic T₀ M₀ := IsAlgClosure.isAlgebraic
  have : Normal T₀ M₀ := IsAlgClosure.normal T₀ M₀
  let ι : M₀ →ₐ[T₀] M := IsAlgClosed.lift
  let : Algebra M₀ M := ι.toRingHom.toAlgebra
  have : IsScalarTower T₀ M₀ M := IsScalarTower.of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  -- `E₀` is the splitting field of `p`, and `E = T · E₀` that of `p` over `T`.
  obtain ⟨p, hp, hpE₀⟩ := IsGalois.is_separable_splitting_field T₀ E₀
  let p' := p.map (algebraMap T₀ T)
  have hR : p'.rootSet M = p.rootSet M := Polynomial.rootSet_map M T p
  let C : IntermediateField T M := IntermediateField.adjoin T (p'.rootSet M)
  have : p'.IsSplittingField T C :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional T C := Polynomial.IsSplittingField.finiteDimensional C p'
  have : IsGalois T C := IsGalois.of_separable_splitting_field (p := p') hp.map
  have himg : (ι.comp E₀.val) '' p.rootSet E₀ = p.rootSet M :=
    (Polynomial.IsSplittingField.splits E₀ p).image_rootSet _
  have hroot (r : M) (hr : r ∈ p'.rootSet M) : ∃ e : E₀, ι (e : M₀) = r := by
    rw [hR, ← himg] at hr
    obtain ⟨e, -, rfl⟩ := hr
    exact ⟨e, rfl⟩
  have hE₀C (x : E₀) : ι x ∈ C := by
    have h1 : E₀ = IntermediateField.adjoin T₀ (p.rootSet M₀) :=
      (IntermediateField.isSplittingField_iff.mp hpE₀).2
    have h2 : E₀.map ι ≤ C.restrictScalars T₀ := by
      rw [h1, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, hr, rfl⟩
      exact IntermediateField.subset_adjoin T _ (hR ▸ Polynomial.rootSet_mapsTo ι hr)
    exact h2 ⟨x, x.2, rfl⟩
  let j : E₀ →+* C :=
    { toFun := fun x ↦ ⟨ι x, hE₀C x⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ι (x : M₀) y)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun x y ↦ Subtype.ext (map_add ι (x : M₀) y) }
  let : Algebra E₀ C := j.toAlgebra
  have : IsScalarTower T₀ E₀ C :=
    IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext (ι.commutes a).symm
  -- Restriction `Gal(E/T) → Gal(E₀/T₀)` is an isomorphism.
  let res : Gal(C/T) →* Gal(E₀/T₀) :=
    (AlgEquiv.restrictNormalHom E₀).comp (AlgEquiv.restrictScalarsHom T₀)
  have hres (g : Gal(C/T)) (x : E₀) : ι (res g x : M₀) = (g (algebraMap E₀ C x) : M) :=
    congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (g.restrictScalars T₀) E₀ x)
  have hext (g : Gal(M/T)) (h : ∀ e : E₀, g (ι (e : M₀)) = ι (e : M₀)) : ∀ x ∈ C, g x = x := by
    refine (AlgEquiv.restrictNormal_eq_one_iff C g).mp (AlgEquiv.coe_toAlgHom_injective ?_)
    refine IntermediateField.algHom_ext_of_eq_adjoin T (S := C) (s := p'.rootSet M) rfl ?_
    intro r hr
    obtain ⟨e, rfl⟩ := hroot r hr
    exact Subtype.ext ((AlgEquiv.restrictNormal_apply C g _).trans (h e))
  have hinj : Function.Injective res := by
    refine (injective_iff_map_eq_one res).mpr fun g hg ↦ ?_
    have hfix : ∀ e : E₀, g (algebraMap E₀ C e) = algebraMap E₀ C e := fun e ↦
      Subtype.ext ((hres g e).symm.trans (by rw [hg]; rfl))
    apply AlgEquiv.coe_toAlgHom_injective
    refine IntermediateField.algHom_ext_of_eq_adjoin T (S := C) (s := p'.rootSet M) rfl ?_
    intro r hr
    obtain ⟨e, rfl⟩ := hroot r hr
    exact hfix e
  have hsurj : Function.Surjective res := by
    suffices h : IntermediateField.fixedField res.range = ⊥ by
      rw [← MonoidHom.range_eq_top, ← IntermediateField.fixingSubgroup_fixedField res.range, h,
        IntermediateField.fixingSubgroup_bot]
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hfix : algebraMap E₀ C x ∈ (⊥ : IntermediateField T C) :=
      (IsGalois.mem_bot_iff_fixed _).mpr fun g ↦ Subtype.ext (by
        rw [← hres, hx _ ⟨g, rfl⟩]
        rfl)
    obtain ⟨t, ht⟩ := IntermediateField.mem_bot.mp hfix
    have ht' : algebraMap T M t = ι x := congrArg Subtype.val ht
    have halg : IsAlgebraic T₀ t := by
      rw [← isAlgebraic_algebraMap_iff (algebraMap T M).injective, ht']
      exact (Algebra.IsAlgebraic.isAlgebraic (x : M₀)).algHom ι
    obtain ⟨t₀, rfl⟩ :=
      RatFuncConstantExtension.mem_range_of_isAlgebraic k₀ K T₀ T hT₀ hT hgen t halg
    have h : ι (algebraMap T₀ M₀ t₀) = ι x := by
      rw [ι.commutes, ← ht', ← IsScalarTower.algebraMap_apply T₀ T M]
    exact IntermediateField.mem_bot.mpr ⟨t₀, Subtype.ext (ι.toRingHom.injective h)⟩
  -- The places of `T` above `S₀`.
  choose f hf hfu using RatFuncConstantExtension.existsUnique_place_above k₀ K T₀ T hT₀ hT hgen
  have hfinj : Function.Injective f := fun a b h ↦
    Place.ext (funext fun x ↦ (hf a x).symm.trans (by rw [h]; exact hf b x))
  refine ⟨f '' S₀, C, hS₀.image f, Set.ncard_image_of_injective S₀ hfinj, inferInstance,
    inferInstance, ?_, ⟨MulEquiv.ofBijective res ⟨hinj, hsurj⟩⟩⟩
  -- Inertia outside `f '' S₀` restricts to inertia of `M₀` outside `S₀`, which fixes `E₀`.
  rintro σ ⟨W, P, hPS, hW, τ, hτ, rfl⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  refine hext τ.val fun e ↦ ?_
  let σ₀ : Gal(M₀/T₀) := (τ.val.restrictScalars T₀).restrictNormal M₀
  have hσ₀ (y : M₀) : algebraMap M₀ M (σ₀ y) = τ.val (algebraMap M₀ M y) :=
    AlgEquiv.restrictNormal_commutes _ M₀ y
  let W₀ := W.comap (algebraMap M₀ M)
  have hW₀stab := mem_decompositionSubgroup_comap (algebraMap M₀ M) σ₀ τ.val hσ₀ W τ.2
  have hW₀in := sub_mem_nonunits_comap (algebraMap M₀ M) σ₀ τ.val hσ₀ W fun y hy ↦
    (mem_inertiaSubgroup_iff_sub_mem_nonunits τ).mp hτ ⟨y, hy⟩
  have hW₀ (x : T₀) : algebraMap T₀ M₀ x ∈ W₀ ↔
      (algebraMap T₀ T x = 0 ∨ 0 ≤ P.ord (algebraMap T₀ T x)) := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply T₀ M₀ M,
      IsScalarTower.algebraMap_apply T₀ T M, hW]
  have hfix₀ : σ₀ e = e := by
    rcases RatFuncConstantExtension.restrict_trivial_or_place k₀ K T₀ T hT₀ hT hgen P with
      htriv | ⟨P₀, hP₀⟩
    · have hall := mem_of_algebraMap_mem W₀ fun a ↦ by
        rw [hW₀]
        by_cases ha : a = 0
        · exact .inl (by rw [ha, map_zero])
        · exact .inr (htriv a ha).ge
      have h := hW₀in e (hall e)
      rw [ValuationSubring.mem_nonunits_iff_or] at h
      exact sub_eq_zero.mp (h.resolve_right fun h' ↦ h' (hall _))
    · have hP₀S : P₀ ∉ S₀ := fun h ↦ hPS ⟨P₀, h, (hfu P₀ P hP₀).symm⟩
      have hmem : σ₀ ∈ inertiaSetOverPlaces M₀ S₀ᶜ := by
        refine ⟨W₀, P₀, hP₀S, fun x ↦ ?_, ⟨σ₀, hW₀stab⟩,
          (mem_inertiaSubgroup_iff_sub_mem_nonunits _).mpr fun y ↦ hW₀in y y.2, rfl⟩
        rw [hW₀, hP₀, map_eq_zero_iff _ (algebraMap T₀ T).injective]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (hE₀ hmem) e e.2
  change τ.val (algebraMap M₀ M e) = algebraMap M₀ M e
  rw [← hσ₀, hfix₀]

/-- **Standard result.** Descent of a finite Galois cover of a punctured projective line along an
extension of algebraically closed fields. Let `k₀ ⊆ K` be algebraically closed fields of
characteristic zero, `T₀ ≅ k₀(t)` and `T ≅ K(t)` with `T` generated over `K` by `T₀`. Let `E` be
a finite Galois extension of `T` unramified outside a finite set `S` of places, each of which lies
over a place of `T₀` (a point of `ℙ¹(k₀)`). Then some finite Galois extension `E₀` of `T₀` has the
same Galois group and is unramified outside a set of `#S` places (the places below `S`).

Geometrically: with `S₀` the points below `S` and `U₀ = ℙ¹_{k₀} ∖ S₀`, the map
`π₁(U₀ ×_{k₀} K) → π₁(U₀)` is an isomorphism, so the quotient `Gal(E / T)` of the source is a
quotient of `π₁(U₀)`. In characteristic zero every cover is tame: A. Landesman, *Invariance of
the tame fundamental group under base change between algebraically closed fields*, Essent.
Number Theory 3 (2024), 1–18, Thm. 1.1 (Prop. 2.10 for curves); SGA 1 (A. Grothendieck,
*Revêtements étales et groupe fondamental*, LNM 224, 1971), Exp. XIII, Prop. 4.6 with
`Y = Spec K`. When `E` is generated over `T` by elements algebraic over `T₀` the descent is
elementary: `E₀` is the algebraic closure of `T₀` in `E`.

Searched Mathlib, openai/math, TauCeti, belyi and pi1. belyi proves descent of finite étale
covers to an algebraically closed subfield algebraic over `ℚ` for covers defined over it
(`Belyi.Converse.fEtDescent`); pi1 proves that primes of integral closures of `k₀[t]` lie under
primes after base change (`AffOrbicurve.exists_comap_bc_eq`). This result needs further
decomposition. -/
theorem exists_descent_punctured_line (k₀ K T₀ T M₀ M : Type) [Field k₀] [Field K]
    [Field T₀] [Field T] [Field M₀] [Field M] [IsAlgClosed k₀] [IsAlgClosed K] [CharZero k₀]
    [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T] [Algebra k₀ T]
    [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T] [Algebra T₀ M₀] [IsAlgClosure T₀ M₀]
    [Algebra T M] [IsAlgClosure T M]
    (hT₀ : Nonempty (T₀ ≃ₐ[k₀] RatFunc k₀)) (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap T₀ T)) = ⊤)
    (S : Set (Place K T)) (hS : S.Finite)
    (hSdef : ∀ P ∈ S, ∃ P₀ : Place k₀ T₀, ∀ x : T₀, P.ord (algebraMap T₀ T x) = P₀.ord x)
    (E : IntermediateField T M) [FiniteDimensional T E] [IsGalois T E]
    (hE : inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup) :
    ∃ (S₀ : Set (Place k₀ T₀)) (E₀ : IntermediateField T₀ M₀), S₀.Finite ∧
      S₀.ncard = S.ncard ∧ FiniteDimensional T₀ E₀ ∧ IsGalois T₀ E₀ ∧
      inertiaSetOverPlaces M₀ S₀ᶜ ⊆ E₀.fixingSubgroup ∧
      Nonempty (Gal(E₀ / T₀) ≃* Gal(E / T)) := by
  sorry

/-- A place of `T/K` with an element of order one in a subfield `T₀/k₀` restricts to a place of
`T₀/k₀`. -/
theorem exists_place_restrict {k₀ K T₀ T : Type} [Field k₀] [Field K] [Field T₀] [Field T]
    [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T] [Algebra k₀ T]
    [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T] (P : Place K T)
    (h : ∃ z : T₀, P.ord (algebraMap T₀ T z) = 1) :
    ∃ P₀ : Place k₀ T₀, ∀ x : T₀, P.ord (algebraMap T₀ T x) = P₀.ord x := by
  have hne {x : T₀} (hx : x ≠ 0) : algebraMap T₀ T x ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap T₀ T).injective).mpr hx
  refine ⟨{ ord := fun x ↦ P.ord (algebraMap T₀ T x)
            ord_zero := by simp only [map_zero, P.ord_zero]
            ord_mul := fun hx hy ↦ by
              simp only [map_mul]
              exact P.ord_mul (hne hx) (hne hy)
            min_ord_le := fun hxy ↦ by
              simp only [map_add]
              exact P.min_ord_le (by rw [← map_add]; exact hne hxy)
            ord_algebraMap := fun a ↦ by
              rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k₀ K T]
              exact P.ord_algebraMap _
            exists_ord_one := h }, fun _ ↦ rfl⟩

/-- Every finite subset of an algebraically closed field of characteristic zero lies in a
countable algebraically closed subfield. -/
theorem exists_countable_isAlgClosed_subfield {k : Type} [Field k] [IsAlgClosed k]
    (C : Set k) (hC : C.Finite) :
    ∃ k₀ : Subfield k, IsAlgClosed k₀ ∧ Countable k₀ ∧ C ⊆ k₀ := by
  let F := Subfield.closure C
  have hF : Cardinal.mk F ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max C).trans
      (max_le (Cardinal.lt_aleph0_iff_set_finite.mpr hC).le le_rfl)
  let A := algebraicClosure F k
  have : IsAlgClosed A := (algebraicClosure.isAlgClosure (F := F) (E := k)).isAlgClosed
  have : Module.IsTorsionFree F A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap F A).injective
  have hA : Cardinal.mk A ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max F A).trans (max_le hF le_rfl)
  refine ⟨A.toSubfield, inferInstanceAs (IsAlgClosed A), ?_, fun x hx ↦ ?_⟩
  · exact Cardinal.mk_le_aleph0_iff.mp hA
  · exact A.algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

/-- Every countable field of characteristic zero embeds into `ℂ`. -/
theorem nonempty_ringHom_complex_of_countable (L : Type) [Field L] [CharZero L] [Countable L] :
    Nonempty (L →+* ℂ) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ L
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hC : Cardinal.mk (b : Set ℂ) = Cardinal.continuum := by
    have := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' (R := ℚ)
      ((↑) : b → ℂ) hb (le_of_eq Cardinal.mkRat)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    rw [← this, Cardinal.mk_complex]
  have hs' : Cardinal.mk s ≤ Cardinal.mk b := by
    rw [hC]
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
  obtain ⟨e⟩ := hs'
  let w : s → ℂ := fun i ↦ (e i : ℂ)
  have hw : AlgebraicIndependent ℚ w := hb.1.comp e e.injective
  let g : MvPolynomial s ℚ →+* ℂ := (MvPolynomial.aeval (R := ℚ) w).toRingHom
  have hinj : Function.Injective g := algebraicIndependent_iff_injective_aeval.mp hw
  let R := Algebra.adjoin ℚ (Set.range ((↑) : s → L))
  let φ : R →+* ℂ := g.comp hs.1.aevalEquiv.symm.toRingEquiv.toRingHom
  have hφ : Function.Injective φ := hinj.comp hs.1.aevalEquiv.symm.injective
  let : Algebra R ℂ := φ.toAlgebra
  have : Algebra.IsAlgebraic R L := hs.isAlgebraic
  have : Module.IsTorsionFree R ℂ := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact hφ
  have : Module.IsTorsionFree R L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact Subtype.val_injective
  exact ⟨(IsAlgClosed.lift (M := ℂ) (R := R) (S := L)).toRingHom⟩

/-- The map `k₀(t) → K(t)` induced by a field embedding `k₀ → K`. -/
def ratFuncMap {k₀ K : Type} [Field k₀] [Field K] (f : k₀ →+* K) : RatFunc k₀ →+* RatFunc K :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective f
      f.injective))

theorem ratFuncMap_div {k₀ K : Type} [Field k₀] [Field K] (f : k₀ →+* K) (p q : k₀[X]) :
    ratFuncMap f (algebraMap _ _ p / algebraMap _ _ q) =
      algebraMap _ _ (p.map f) / algebraMap _ _ (q.map f) := by
  rw [ratFuncMap, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  rfl

theorem ratFuncMap_algebraMap {k₀ K : Type} [Field k₀] [Field K] (f : k₀ →+* K) (p : k₀[X]) :
    ratFuncMap f (algebraMap _ _ p) = algebraMap _ _ (p.map f) := by
  simpa using ratFuncMap_div f p 1

theorem ratFuncMap_C {k₀ K : Type} [Field k₀] [Field K] (f : k₀ →+* K) (a : k₀) :
    ratFuncMap f (RatFunc.C a) = RatFunc.C (f a) := by
  rw [← RatFunc.algebraMap_C, ratFuncMap_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]

theorem ratFuncMap_X {k₀ K : Type} [Field k₀] [Field K] (f : k₀ →+* K) :
    ratFuncMap f RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncMap_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

/-- An element of `K(t)` whose numerator and denominator have coefficients in the image of
`k₀ → K` comes from `k₀(t)`. -/
theorem exists_ratFuncMap_eq {k₀ K : Type} [Field k₀] [Field K] (f : k₀ →+* K)
    (g : RatFunc K) (hn : ∀ c ∈ g.num.coeffs, c ∈ Set.range f)
    (hd : ∀ c ∈ g.denom.coeffs, c ∈ Set.range f) :
    ∃ g₀ : RatFunc k₀, ratFuncMap f g₀ = g := by
  have hl (p : K[X]) (hp : ∀ c ∈ p.coeffs, c ∈ Set.range f) : ∃ q : k₀[X], q.map f = p := by
    refine (Polynomial.mem_lifts p).mp ((Polynomial.lifts_iff_coeff_lifts p).mpr fun n ↦ ?_)
    by_cases h : p.coeff n = 0
    · exact ⟨0, by rw [h, map_zero]⟩
    · exact hp _ (Polynomial.coeff_mem_coeffs h)
  obtain ⟨q₁, hq₁⟩ := hl g.num hn
  obtain ⟨q₂, hq₂⟩ := hl g.denom hd
  exact ⟨algebraMap _ _ q₁ / algebraMap _ _ q₂, by
    rw [ratFuncMap_div, hq₁, hq₂, RatFunc.num_div_denom]⟩

/-- `T` is generated over `K` by the image of `k₀(t)` under `k₀(t) → K(t) ≅ T`. -/
theorem adjoin_range_ratFuncMap_eq_top {k₀ K T : Type} [Field k₀] [Field K] [Field T]
    [Algebra K T] (f : k₀ →+* K) (e : T ≃ₐ[K] RatFunc K) :
    IntermediateField.adjoin K (Set.range (e.symm.toRingHom.comp (ratFuncMap f))) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : e x ∈ K⟮(RatFunc.X : RatFunc K)⟯ := RatFunc.adjoin_X (K := K) ▸ trivial
  have h1 : e.symm (e x) ∈ (K⟮(RatFunc.X : RatFunc K)⟯).map e.symm.toAlgHom :=
    (IntermediateField.mem_map _).mpr ⟨_, hx, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
  refine IntermediateField.adjoin.mono K _ _ ?_ (by simpa using h1)
  rintro _ rfl
  exact ⟨RatFunc.X, by simp [ratFuncMap_X]⟩

/-- `exists_descent_punctured_line` for `k₀(t) → K(t) ≅ T` induced by an embedding `f : k₀ → K`,
when every place of `S` has an element of order one coming from `k₀(t)`. -/
theorem exists_descent_ratFunc (k₀ K T M : Type) [Field k₀] [Field K] [Field T] [Field M]
    [IsAlgClosed k₀] [IsAlgClosed K] [CharZero k₀] [Algebra K T] [Algebra T M]
    [IsAlgClosure T M] (f : k₀ →+* K) (e : T ≃ₐ[K] RatFunc K) (S : Set (Place K T))
    (hS : S.Finite) (hSdef : ∀ P ∈ S, ∃ z : RatFunc k₀, P.ord (e.symm (ratFuncMap f z)) = 1)
    (E : IntermediateField T M) [FiniteDimensional T E] [IsGalois T E]
    (hE : inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup) :
    ∃ (S₀ : Set (Place k₀ (RatFunc k₀)))
      (E₀ : IntermediateField (RatFunc k₀) (AlgebraicClosure (RatFunc k₀))), S₀.Finite ∧
      S₀.ncard = S.ncard ∧ FiniteDimensional (RatFunc k₀) E₀ ∧ IsGalois (RatFunc k₀) E₀ ∧
      inertiaSetOverPlaces (AlgebraicClosure (RatFunc k₀)) S₀ᶜ ⊆ E₀.fixingSubgroup ∧
      Nonempty (Gal(E₀ / RatFunc k₀) ≃* Gal(E / T)) := by
  let : Algebra k₀ K := f.toAlgebra
  let : Algebra (RatFunc k₀) T := (e.symm.toRingHom.comp (ratFuncMap f)).toAlgebra
  let : Algebra k₀ T := ((algebraMap K T).comp f).toAlgebra
  have : IsScalarTower k₀ K T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k₀ (RatFunc k₀) T := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap K T (f a) = e.symm (ratFuncMap f (algebraMap k₀ (RatFunc k₀) a))
    rw [RatFunc.algebraMap_eq_C, ratFuncMap_C, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  exact exists_descent_punctured_line k₀ K (RatFunc k₀) T _ M ⟨AlgEquiv.refl⟩ ⟨e⟩
    (adjoin_range_ratFuncMap_eq_top f e) S hS
    (fun P hP ↦ exists_place_restrict P (hSdef P hP)) E hE

/-- `exists_baseChange_punctured_line` for `k₀(t) → K(t) ≅ T` induced by an embedding
`f : k₀ → K`. -/
theorem exists_baseChange_ratFunc (k₀ K T M : Type) [Field k₀] [Field K] [Field T] [Field M]
    [IsAlgClosed k₀] [IsAlgClosed K] [CharZero k₀] [Algebra K T] [Algebra T M]
    [IsAlgClosure T M] (f : k₀ →+* K) (e : T ≃ₐ[K] RatFunc K)
    (S₀ : Set (Place k₀ (RatFunc k₀))) (hS₀ : S₀.Finite)
    (E₀ : IntermediateField (RatFunc k₀) (AlgebraicClosure (RatFunc k₀)))
    [FiniteDimensional (RatFunc k₀) E₀] [IsGalois (RatFunc k₀) E₀]
    (hE₀ : inertiaSetOverPlaces (AlgebraicClosure (RatFunc k₀)) S₀ᶜ ⊆ E₀.fixingSubgroup) :
    ∃ (S : Set (Place K T)) (E : IntermediateField T M), S.Finite ∧ S.ncard = S₀.ncard ∧
      FiniteDimensional T E ∧ IsGalois T E ∧ inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup ∧
      Nonempty (Gal(E / T) ≃* Gal(E₀ / RatFunc k₀)) := by
  let : Algebra k₀ K := f.toAlgebra
  let : Algebra (RatFunc k₀) T := (e.symm.toRingHom.comp (ratFuncMap f)).toAlgebra
  let : Algebra k₀ T := ((algebraMap K T).comp f).toAlgebra
  have : IsScalarTower k₀ K T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k₀ (RatFunc k₀) T := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap K T (f a) = e.symm (ratFuncMap f (algebraMap k₀ (RatFunc k₀) a))
    rw [RatFunc.algebraMap_eq_C, ratFuncMap_C, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  exact exists_baseChange_punctured_line k₀ K (RatFunc k₀) T _ M ⟨AlgEquiv.refl⟩ ⟨e⟩
    (adjoin_range_ratFuncMap_eq_top f e) S₀ hS₀ E₀ hE₀

end SectionConjecture.Standard
