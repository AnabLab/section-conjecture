import SectionConjecture.Curves.LineInertia
import SectionConjecture.PartI.InertiaProlongation
import SectionConjecture.Standard.PuncturedLineSpecializePlaces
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

namespace LineDescent

open IsDedekindDomain _root_.ValuationSubring

variable {K T M : Type} [Field K] [Field T] [Field M] [Algebra K T] [Algebra T M]

/-- Integrality at every prolongation of a place, expressed by the coefficients of the
minimal polynomial. This is the local condition used for specialization in the proof
of Landesman, *Invariance of the tame fundamental group under base change between
algebraically closed fields*, Lemma 2.6. -/
def RegularAt (P : Place K T) {L : Type} [Field L] [Algebra T L] (x : L) : Prop :=
  ∀ i, (minpoly T x).coeff i ∈ P.valuationSubring

/-- A polynomial integral at `P` with leading coefficient one has all its roots integral
at every prolongation of `P`. -/
theorem RegularAt.mem {P : Place K T} {L : Type} [Field L] [Algebra T L] [Algebra.IsIntegral T L]
    {x : L} (hx : RegularAt P x) (V : ValuationSubring L)
    (hV : ∀ t : T, algebraMap T L t ∈ V ↔ t = 0 ∨ 0 ≤ P.ord t) : x ∈ V := by
  let A := P.valuationSubring
  let : Algebra A L := ((algebraMap T L).comp A.subtype).toAlgebra
  have : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hlift : minpoly T x ∈ Polynomial.lifts (algebraMap A T) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_, hx i⟩, rfl⟩
  obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift
    (minpoly.monic (Algebra.IsIntegral.isIntegral x))
  have hi : IsIntegral A x := by
    refine ⟨q, hm, ?_⟩
    rw [IsScalarTower.algebraMap_eq A T L, ← Polynomial.eval₂_map, hq]
    exact minpoly.aeval T x
  let : Algebra A V := ((algebraMap A L).codRestrict V fun t => (hV _).mpr t.2).toAlgebra
  have : IsScalarTower A V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hi.tower_top (A := V))
  exact hz ▸ z.2

private theorem eq_one_of_reduces_to_identity [CharZero T] [IsAlgClosure T M]
    {E : IntermediateField T M} [FiniteDimensional T E] [IsGalois T E]
    {S : Set (Place K T)} (hE : inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup)
    {P : Place K T} (hP : P ∉ S) (σ : Gal(E/T)) (V : ValuationSubring E)
    (hV : V.comap (algebraMap T E) = P.valuationSubring)
    (hstab : ∀ x : E, σ x ∈ V ↔ x ∈ V)
    (hres : ∀ x : V, V.valuation (σ x.val - x.val) < 1) : σ = 1 := by
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed T
  have : IsAlgClosure E M := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := T) E⟩
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom E : Gal(M/T) →* Gal(E/T)) :=
    AlgEquiv.restrictNormalHom_surjective M
  obtain ⟨τ, hτ⟩ := hs σ
  have hτσ (x : E) : τ (algebraMap E M x) = algebraMap E M (σ x) := by
    rw [← hτ]
    exact (τ.restrictNormal_commutes E x).symm
  obtain ⟨W, g, hw, hg, he⟩ :=
    PartI.exists_inertia_lift_of_valuation τ σ hτσ V hstab hres
  have hW (x : T) : algebraMap T M x ∈ W ↔ x = 0 ∨ 0 ≤ P.ord x := by
    rw [IsScalarTower.algebraMap_apply T E M]
    change algebraMap T E x ∈ W.comap (algebraMap E M) ↔ _
    rw [hw]
    change x ∈ V.comap (algebraMap T E) ↔ _
    rw [hV]
    rfl
  have hfix := hE ⟨W, P, hP, hW, g, hg, rfl⟩
  refine AlgEquiv.ext fun x => (algebraMap E M).injective ?_
  rw [← he]
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mp hfix _ x.property

/-- A finite Bézout identity detecting that an automorphism has no fixed point on a
fiber. The coefficients and the arguments of the differences must all be regular. -/
structure Identity (L : Type) [Field L] where
  n : ℕ
  x : Fin n → L
  b : Fin n → L

namespace Identity

variable {L : Type} [Field L]

/-- The fixed-point ideal contains one. -/
def Holds (c : Identity L) (g : L → L) : Prop :=
  ∑ i, c.x i * (g (c.b i) - c.b i) = 1

/-- All entries of the identity are integral at the given base place. -/
def Regular [Algebra T L] (c : Identity L) (P : Place K T) : Prop :=
  ∀ i, RegularAt P (c.x i) ∧ RegularAt P (c.b i)

end Identity

set_option maxHeartbeats 400000 in
/-- A fixed-point-free fiber supplies an integral Bézout identity. This is the local
algebra for the specialization of a finite Galois cover in Landesman, Lemma 2.6.
If the differences belong to a maximal ideal, the fraction formula at that prime
makes the automorphism inertial, hence trivial by lifting to the algebraic closure. -/
theorem exists_identity [CharZero K] [WeilCurves.FunctionField.IsFunctionField K T]
    [IsAlgClosure T M] {E : IntermediateField T M} [FiniteDimensional T E] [IsGalois T E]
    {S : Set (Place K T)} (hE : inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup)
    {P : Place K T} (hP : P ∉ S) (σ : Gal(E/T)) (hσ : σ ≠ 1) :
    ∃ c : Identity E, c.Holds σ ∧ c.Regular P := by
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap K T).injective
  let A := P.valuationSubring
  have : IsDiscreteValuationRing A := WeilCurves.FunctionField.Place.isDiscreteValuationRing P.toWC
  let : Algebra A E := ((algebraMap T E).comp A.subtype).toAlgebra
  have : IsScalarTower A T E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := integralClosure A E
  let : IsDedekindDomain B := integralClosure.isDedekindDomain A T E
  let : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension A T E B
  let γ (b : B) : B := ⟨σ b, IsIntegral.map σ (show IsIntegral A (b : E) from b.2)⟩
  let I := Ideal.span (Set.range fun b => γ b - b)
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal I hne
    have hd (b : B) : γ b - b ∈ Q := hIQ (Ideal.subset_span ⟨b, rfl⟩)
    have hn : Q ≠ ⊥ := by
      rintro rfl
      have hf (b : B) : σ (algebraMap B E b) = algebraMap B E b :=
        congrArg (algebraMap B E) (sub_eq_zero.mp (Ideal.mem_bot.mp (hd b)))
      refine hσ (AlgEquiv.ext fun x => ?_)
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := B) x
      rw [map_div₀, hf, hf]
      rfl
    let v : HeightOneSpectrum B := ⟨Q, hQ.isPrime, hn⟩
    let V := v.valuationSubringAtPrime E
    have hV : V = (v.valuation E).valuationSubring :=
      v.valuationSubringAtPrime_eq_valuationSubring
    have hVne : V ≠ ⊤ := WeilCurves.FunctionField.valuationSubringAtPrime_ne_top v
    have hVA : V.comap (algebraMap T E) = A := by
      refine (A.eq_of_le_of_ne_top ?_ ?_).symm
      · intro a ha
        change algebraMap T E a ∈ V
        exact WeilCurves.FunctionField.algebraMap_mem_valuationSubringAtPrime v
          (algebraMap A B ⟨a, ha⟩)
      · intro ht
        exact hVne (top_unique fun x _ => mem_of_algebraMap_mem (F₀ := T) V
          (fun t => (ht ▸ trivial : t ∈ V.comap (algebraMap T E))) x)
    have hres (x : V) : V.valuation (σ x.val - x.val) < 1 := by
      have hVlt (y : E) : V.valuation y < 1 ↔ v.valuation E y < 1 := by
        rw [hV]
        exact Valuation.isEquiv_iff_val_lt_one.mp
          (v.valuation E).isEquiv_valuation_valuationSubring.symm
      rw [hVlt]
      have hx : (x : E) ∈ V.toSubring := x.2
      rw [show V.toSubring =
        (Localization.subalgebra.ofField E v.asIdeal.primeCompl
          v.asIdeal.primeCompl_le_nonZeroDivisors).toSubring from
        v.valuationSubringAtPrime_toSubring] at hx
      change ∃ (a b : B) (_ : b ∈ v.asIdeal.primeCompl),
        (x : E) = algebraMap B E a * (algebraMap B E b)⁻¹ at hx
      obtain ⟨a, b, hb, hab⟩ := hx
      have hb' : γ b ∉ Q := fun h => hb (by simpa using Q.sub_mem h (hd b))
      have hnum : γ a * b - a * γ b ∈ Q := by
        convert Q.sub_mem (Q.mul_mem_right b (hd a)) (Q.mul_mem_left a (hd b)) using 1
        ring
      have hnz (c : B) (hc : c ∉ Q) : algebraMap B E c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective B E)).mpr
          (fun h => hc (h ▸ Q.zero_mem))
      have hγ (c : B) : σ (algebraMap B E c) = algebraMap B E (γ c) := rfl
      rw [hab, ← div_eq_mul_inv, map_div₀, hγ, hγ, div_sub_div _ _ (hnz _ hb') (hnz _ hb),
        ← map_mul, ← map_mul, ← map_sub, map_div₀, map_mul,
        v.valuation_eq_one_iff_notMem.mpr hb', v.valuation_eq_one_iff_notMem.mpr hb,
        mul_one, div_one]
      exact (v.valuation_lt_one_iff_mem _).mpr (by simpa only [mul_comm] using hnum)
    have hstab : V = V.comap σ.toRingHom := by
      have : IsDiscreteValuationRing V :=
        WeilCurves.FunctionField.isDiscreteValuationRing_of_le V hVne
          (WeilCurves.FunctionField.algebraMap_mem_valuationSubringAtPrime v)
      refine V.eq_of_le_of_ne_top ?_ ?_
      · intro x hx
        change σ x ∈ V
        rw [← V.valuation_le_one_iff]
        have he := (V.valuation.map_add (σ x - x) x).trans
          (max_le (hres ⟨x, hx⟩).le ((V.valuation_le_one_iff _).mpr hx))
        simpa using he
      · intro ht
        refine hVne (top_unique fun x _ => ?_)
        have hx : σ.symm x ∈ V.comap σ.toRingHom := ht ▸ trivial
        change σ (σ.symm x) ∈ V at hx
        simpa using hx
    exact hσ (eq_one_of_reduces_to_identity hE hP σ V hVA
      (fun x => show x ∈ V.comap σ.toRingHom ↔ x ∈ V by rw [← hstab]) hres)
  have h1 : (1 : B) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨n, x, b, hxb⟩ := Submodule.mem_span_set'.mp h1
  choose c hc using fun i => (b i).2
  have hreg (a : B) : RegularAt P (a : E) := by
    intro i
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' T (show IsIntegral A (a : E) from a.2),
      Polynomial.coeff_map]
    exact ((minpoly A (a : E)).coeff i).2
  refine ⟨⟨n, fun i => x i, fun i => c i⟩, ?_, fun i => ⟨hreg _, hreg _⟩⟩
  have he := congrArg (algebraMap B E) hxb
  rw [map_sum, map_one] at he
  unfold Identity.Holds
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hc i, smul_eq_mul, map_mul, map_sub]
  rfl

open Filter

private theorem eventually_regular [CharZero K] [WeilCurves.FunctionField.IsFunctionField K T]
    {L : Type} [Field L] [Algebra T L] (x : L) :
    ∀ᶠ P : Place K T in cofinite, RegularAt P x := by
  let f := minpoly T x
  have h : ∀ᶠ P : Place K T in cofinite, ∀ i ∈ f.support, f.coeff i ∈ P.valuationSubring := by
    refine (eventually_all_finset _).mpr fun i _ => eventually_cofinite.mpr ?_
    exact (WeilCurves.FunctionField.Place.finite_setOf_notMem (k := K) (f.coeff i)).preimage
      (Place.equivWC K T).injective.injOn
  filter_upwards [h] with P hP
  intro i
  by_cases hi : i ∈ f.support
  · exact hP i hi
  · change f.coeff i ∈ _
    rw [notMem_support_iff.mp hi]
    exact P.valuationSubring.zero_mem

/-- The specialization data are finite. Away from the finitely many poles of the
minimal polynomial coefficients, a single difference and its inverse suffice. -/
theorem exists_finite_identities [CharZero K] [WeilCurves.FunctionField.IsFunctionField K T]
    [IsAlgClosure T M] {E : IntermediateField T M} [FiniteDimensional T E] [IsGalois T E]
    {S : Set (Place K T)} (hE : inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup)
    (σ : Gal(E/T)) (hσ : σ ≠ 1) :
    ∃ C : Set (Identity E), C.Finite ∧ (∀ c ∈ C, c.Holds σ) ∧
      ∀ P ∉ S, ∃ c ∈ C, c.Regular P := by
  have hm : ∃ a, σ a ≠ a := by
    by_contra! h
    exact hσ (AlgEquiv.ext h)
  obtain ⟨a, ha⟩ := hm
  let c : Identity E := ⟨1, fun _ => (σ a - a)⁻¹, fun _ => a⟩
  have hc : c.Holds σ := by simp [Identity.Holds, c, sub_ne_zero.mpr ha]
  let bad := {P : Place K T | P ∉ S ∧ ¬ c.Regular P}
  have hgood : ∀ᶠ P : Place K T in cofinite, c.Regular P := by
    filter_upwards [eventually_regular (K := K) (T := T) (σ a - a)⁻¹,
      eventually_regular (K := K) (T := T) a] with P hx hb
    exact fun _ => ⟨hx, hb⟩
  have hbad : bad.Finite := (eventually_cofinite.mp hgood).subset fun _ h => h.2
  choose d hd hr using fun P : bad => exists_identity hE P.2.1 σ hσ
  have : Finite bad := hbad
  refine ⟨insert c (Set.range d), (Set.finite_range d).insert c, ?_, ?_⟩
  · rintro _ (rfl | ⟨P, rfl⟩)
    · exact hc
    · exact hd P
  · intro P hP
    by_cases h : c.Regular P
    · exact ⟨c, .inl rfl, h⟩
    · let Q : bad := ⟨P, hP, h⟩
      exact ⟨d Q, .inr ⟨Q, rfl⟩, hr Q⟩

variable {G L : Type} [Group G] [Field L] [Algebra T L]

/-- The linear permutation of a basis induced by left translation on its index set. -/
def shift (b : Module.Basis G T L) (g : G) : L ≃ₗ[T] L :=
  b.equiv b (Equiv.mulLeft g)

private theorem shift_apply (b : Module.Basis G T L) (g i : G) :
    shift b g (b i) = b (g * i) := b.equiv_apply _ _ _

/-- A finite multiplication table with a basis indexed by `G`. Left translation preserves
the products of basis elements. Finitely many integral identities for each nonidentity
permutation cover the complement of `S`. -/
def HasTable (G : Type) [Group G] (S : Set (Place K T)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra T L) (b : Module.Basis G T L),
    (∀ g i j, shift b g (b i * b j) = b (g * i) * b (g * j)) ∧
    ∀ g : G, g ≠ 1 → ∃ C : Set (Identity L), C.Finite ∧
      (∀ c ∈ C, c.Holds (shift b g)) ∧ ∀ P ∉ S, ∃ c ∈ C, c.Regular P

/-- The normal basis gives a multiplication table whose permutations are the given
Galois automorphisms. The preceding local argument gives the finite identities. -/
theorem hasTable_of_inertia [CharZero K] [WeilCurves.FunctionField.IsFunctionField K T]
    [IsAlgClosure T M] {E : IntermediateField T M} [FiniteDimensional T E] [IsGalois T E]
    {S : Set (Place K T)} (hE : inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup) :
    HasTable Gal(E/T) S := by
  let b := IsGalois.normalBasis T E
  have hb (g i : Gal(E/T)) : g (b i) = b (g * i) := by
    dsimp [b]
    rw [IsGalois.normalBasis_apply i, IsGalois.normalBasis_apply (g * i), AlgEquiv.mul_apply]
  have he (g : Gal(E/T)) : shift b g = g.toLinearEquiv := by
    apply LinearEquiv.toLinearMap_injective
    exact b.ext fun i => (shift_apply b g i).trans (hb g i).symm
  refine ⟨E, inferInstance, inferInstance, b, fun g i j => ?_, fun g hg => ?_⟩
  · rw [he]
    exact (map_mul g _ _).trans (congrArg₂ (· * ·) (hb g i) (hb g j))
  · rw [he]
    exact exists_finite_identities hE g hg

/-- The finite specialization step of the proof of Landesman, *Invariance of the tame
fundamental group under base change between algebraically closed fields*, Essential
Number Theory 3 (2024), Lemma 2.6, pp. 7–8, expressed in coordinates over a rational
function field. The proof is in `SectionConjecture.Standard.PuncturedLineSpecializePlaces`.

Choose a primitive element, and spread out its monic polynomial, the basis change
matrices, the entries of `A` and the minimal polynomials of those entries. Keep the
primitive polynomial irreducible by constructibility of geometric integrality (or the
bounded degrees of a possible factorization after clearing denominators). Keep the
finitely many poles of the coefficients distinct, including their incidences with the
marked places. At a good specialization to the smaller constants the basis still gives
coordinates, so specialization commutes with their permutations. Each place off the
marks either comes from a tracked pole or avoids all specialized poles. In the latter
case one may take a generic place upstairs. Only the subring generated by `A` needs a
ring homomorphism. -/
theorem exists_finite_specialization (k₀ K T₀ T : Type) [Field k₀] [Field K] [Field T₀]
    [Field T] [IsAlgClosed k₀] [IsAlgClosed K] [CharZero k₀]
    [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T] [Algebra k₀ T]
    [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T]
    (hT₀ : Nonempty (T₀ ≃ₐ[k₀] RatFunc k₀)) (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap T₀ T)) = ⊤)
    (up : Place k₀ T₀ → Place K T)
    (hup : ∀ P x, (up P).ord (algebraMap T₀ T x) = P.ord x)
    (S₀ : Set (Place k₀ T₀)) (hS₀ : S₀.Finite)
    {ι L : Type} [Finite ι] [Field L] [Algebra T L] (b : Module.Basis ι T L)
    (A : Set L) (hA : A.Finite) :
    ∃ (L₀ : Type) (_ : Field L₀) (_ : Algebra T₀ L₀) (b₀ : Module.Basis ι T₀ L₀)
      (f : L → L₀), (∃ φ : Subring.closure A →+* L₀, ∀ z : Subring.closure A, f z = φ z) ∧
      (∀ i, f (b i) = b₀ i) ∧
      (∀ (σ : Equiv.Perm ι) x, x ∈ A → f (b.equiv b σ x) = b₀.equiv b₀ σ (f x)) ∧
      ∀ P₀ ∉ S₀, ∃ P ∉ up '' S₀, ∀ x ∈ A, RegularAt P x → RegularAt P₀ (f x) :=
  exists_specialization_places k₀ K T₀ T hT₀ hT hgen up hup S₀ b A hA

/-- Apply a function entrywise to a Bézout identity. -/
def Identity.map {L₀ : Type} [Field L₀] (f : L → L₀) (c : Identity L) : Identity L₀ :=
  ⟨c.n, f ∘ c.x, f ∘ c.b⟩

private theorem Identity.Holds.map {L₀ : Type} [Field L₀] {c : Identity L} {g : L → L}
    (hc : c.Holds g) (f : L → L₀) (g₀ : L₀ → L₀) (R : Subring L)
    (φ : R →+* L₀) (hf : ∀ z : R, f z = φ z)
    (hx : ∀ i, c.x i ∈ R) (hb : ∀ i, c.b i ∈ R) (hg : ∀ i, g (c.b i) ∈ R)
    (he : ∀ i, f (g (c.b i)) = g₀ (f (c.b i))) : (c.map f).Holds g₀ := by
  let x (i : Fin c.n) : R := ⟨_, hx i⟩
  let b (i : Fin c.n) : R := ⟨_, hb i⟩
  let gb (i : Fin c.n) : R := ⟨_, hg i⟩
  have h : ∑ i, x i * (gb i - b i) = 1 := by
    apply Subtype.ext
    simpa [x, b, gb] using (show ∑ i, c.x i * (g (c.b i) - c.b i) = 1 from hc)
  have hφ := congrArg φ h
  rw [map_sum, map_one] at hφ
  unfold Identity.Holds
  rw [← hφ]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_sub, ← hf, ← hf, ← hf]
  change f (c.x i) * (g₀ (f (c.b i)) - f (c.b i)) =
    f (c.x i) * (f (g (c.b i)) - f (c.b i))
  exact congrArg (fun z => f (c.x i) * (z - f (c.b i))) (he i).symm

/-- Specialize the finite multiplication table and all the fixed-point identities at
once. The regularity comparison supplies one upstairs place for the whole finite set,
so each covering identity at that place works on the specialized fiber. -/
theorem specialize_table (k₀ K T₀ T : Type) [Field k₀] [Field K] [Field T₀]
    [Field T] [IsAlgClosed k₀] [IsAlgClosed K] [CharZero k₀]
    [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T] [Algebra k₀ T]
    [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T]
    (hT₀ : Nonempty (T₀ ≃ₐ[k₀] RatFunc k₀)) (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap T₀ T)) = ⊤)
    (up : Place k₀ T₀ → Place K T)
    (hup : ∀ P x, (up P).ord (algebraMap T₀ T x) = P.ord x)
    (S₀ : Set (Place k₀ T₀)) (hS₀ : S₀.Finite)
    [Finite G] (h : HasTable G (up '' S₀)) : HasTable G S₀ := by
  obtain ⟨L, hL, hTL, b, hmul, hcov⟩ := h
  choose C hfin hholds hcover using fun g : {g : G // g ≠ 1} => hcov g g.2
  let D (g : {g : G // g ≠ 1}) (c : Identity L) : Set L :=
    Set.range c.x ∪ Set.range c.b ∪ Set.range (fun i => shift b g.val (c.b i))
  let A := Set.range b ∪ Set.range (fun p : G × G => b p.1 * b p.2) ∪
    ⋃ g, ⋃ c ∈ C g, D g c
  have hA : A.Finite := by
    refine ((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_iUnion fun g => (hfin g).biUnion fun c _ => ?_)
    exact ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  obtain ⟨L₀, hL₀, hTL₀, b₀, f, ⟨φ, hf⟩, hb, hperm, hreg⟩ :=
    exists_finite_specialization k₀ K T₀ T hT₀ hT hgen up hup S₀ hS₀ b A hA
  have hbA (i) : b i ∈ A := .inl (.inl ⟨i, rfl⟩)
  have hmA (i j) : b i * b j ∈ A := .inl (.inr ⟨(i,j), rfl⟩)
  have he (g : G) (x : L) (hx : x ∈ A) :
      f (shift b g x) = shift b₀ g (f x) := hperm _ x hx
  have hmul' (i j) : f (b i * b j) = b₀ i * b₀ j := by
    let a (i) : Subring.closure A := ⟨b i, Subring.subset_closure (hbA i)⟩
    calc
      f (b i * b j) = φ (a i * a j) := hf (a i * a j)
      _ = f (b i) * f (b j) := by rw [map_mul, ← hf, ← hf]
      _ = b₀ i * b₀ j := by rw [hb, hb]
  have hD {g} {c : Identity L} (hc : c ∈ C g) : D g c ⊆ A :=
    fun _ hx => .inr (Set.mem_iUnion.mpr ⟨g, Set.mem_biUnion hc hx⟩)
  refine ⟨L₀, hL₀, hTL₀, b₀, fun g i j => ?_, fun g hg => ?_⟩
  · rw [← hmul', ← he g _ (hmA i j), hmul, hmul']
  · let u : {g : G // g ≠ 1} := ⟨g, hg⟩
    refine ⟨Identity.map f '' C u, (hfin u).image _, ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact (hholds u c hc).map f _ _ φ hf
        (fun i => Subring.subset_closure (hD hc (.inl (.inl ⟨i, rfl⟩))))
        (fun i => Subring.subset_closure (hD hc (.inl (.inr ⟨i, rfl⟩))))
        (fun i => Subring.subset_closure (hD hc (.inr ⟨i, rfl⟩)))
        (fun i => he g _ (hD hc (.inl (.inr ⟨i, rfl⟩))))
    · intro P₀ hP₀
      obtain ⟨P, hP, hreg'⟩ := hreg P₀ hP₀
      obtain ⟨c, hc, hr⟩ := hcover u P hP
      exact ⟨_, ⟨c, hc, rfl⟩, fun i =>
        ⟨hreg' _ (hD hc (.inl (.inl ⟨i, rfl⟩))) (hr i).1,
         hreg' _ (hD hc (.inl (.inr ⟨i, rfl⟩))) (hr i).2⟩⟩

private theorem exists_shift_equiv [Finite G] (b : Module.Basis G T L)
    (hmul : ∀ g i j, shift b g (b i * b j) = b (g * i) * b (g * j)) :
    IsGalois T L ∧ ∃ e : G ≃* Gal(L/T), ∀ g x, e g x = shift b g x := by
  have : FiniteDimensional T L := b.finiteDimensional_of_finite
  have hm (g : G) (x y : L) : shift b g (x * y) = shift b g x * shift b g y := by
    let f := (shift b g).toLinearMap
    have he : (LinearMap.mul T L).compr₂ f = (LinearMap.mul T L).compl₁₂ f f := by
      apply b.ext
      intro i
      apply b.ext
      intro j
      change shift b g (b i * b j) = shift b g (b i) * shift b g (b j)
      rw [hmul, shift_apply, shift_apply]
    exact DFunLike.congr_fun (DFunLike.congr_fun he x) y
  have h1 (g : G) : shift b g 1 = 1 := by
    obtain ⟨x, hx⟩ := (shift b g).surjective 1
    simpa only [mul_one, hx, one_mul] using (hm g x 1).symm
  let a (g : G) : Gal(L/T) := AlgEquiv.ofLinearEquiv (shift b g) (h1 g) (hm g)
  have ha (g i : G) : a g (b i) = b (g * i) := shift_apply b g i
  have hext (u v : Gal(L/T)) (huv : ∀ i, u (b i) = v (b i)) : u = v := by
    have he : u.toLinearEquiv.toLinearMap = v.toLinearEquiv.toLinearMap := b.ext huv
    exact AlgEquiv.ext fun x => DFunLike.congr_fun he x
  let ρ : G →* Gal(L/T) :=
    { toFun := a
      map_one' := hext (a 1) 1 fun i => by rw [ha, one_mul, AlgEquiv.one_apply]
      map_mul' := fun g h => hext (a (g * h)) (a g * a h) fun i => by
        rw [AlgEquiv.mul_apply, ha, ha, ha, mul_assoc] }
  have hi : Function.Injective ρ := by
    intro g h hgh
    have he := DFunLike.congr_fun (show a g = a h from hgh) (b 1)
    rw [ha, ha, mul_one, mul_one] at he
    exact b.injective he
  let : Fintype G := Fintype.ofFinite G
  have hr : Module.finrank T L = Nat.card G :=
    (Module.finrank_eq_card_basis b).trans Fintype.card_eq_nat_card
  have hcard : Nat.card Gal(L/T) = Nat.card G :=
    le_antisymm ((Nat.card_le_card_of_injective _ (AlgEquiv.coe_toAlgHom_injective
      (R := T) (A₁ := L) (A₂ := L))).trans ((card_algHom_le_finrank T L L).trans_eq hr))
      (Nat.card_le_card_of_injective _ hi)
  exact ⟨IsGalois.of_card_aut_eq_finrank T L (hcard.trans hr.symm),
    MulEquiv.ofBijective ρ ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi, hcard.symm⟩),
    fun _ _ => rfl⟩

private theorem Identity.Holds.not_inertial [Algebra.IsIntegral T L] {g : L → L}
    {c : Identity L} (hc : c.Holds g) {P : Place K T} (hr : c.Regular P)
    (V : ValuationSubring L) (hV : ∀ t : T, algebraMap T L t ∈ V ↔ t = 0 ∨ 0 ≤ P.ord t)
    (hg : ∀ x ∈ V, g x - x ∈ V.nonunits) : False := by
  have hsum : V.valuation (∑ i, c.x i * (g (c.b i) - c.b i)) < 1 := by
    apply V.valuation.map_sum_lt one_ne_zero
    intro i _
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr
      ((hr i).1.mem V hV))).trans_lt
        (V.mem_nonunits_iff.mp (hg _ ((hr i).2.mem V hV)))
  unfold Identity.Holds at hc
  rw [hc, map_one] at hsum
  exact lt_irrefl _ hsum

/-- Recover a Galois field from a multiplication table, and check the required inertia
condition in the prescribed algebraic closure. Translation on a basis is faithful and
already has as many automorphisms as the degree. An inertial nonidentity translation
would put every summand of its local identity in the maximal ideal. -/
theorem exists_cover_of_table [Finite G] (M : Type) [Field M] [Algebra T M]
    [IsAlgClosure T M] {S : Set (Place K T)} (h : HasTable G S) :
    ∃ E : IntermediateField T M, FiniteDimensional T E ∧ IsGalois T E ∧
      inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup ∧ Nonempty (Gal(E/T) ≃* G) := by
  obtain ⟨L, hL, hTL, b, hmul, hcov⟩ := h
  have : FiniteDimensional T L := b.finiteDimensional_of_finite
  obtain ⟨hgal, ρ, hρ⟩ := exists_shift_equiv b hmul
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed T
  let ι : L →ₐ[T] M := IsAlgClosed.lift
  let E := ι.fieldRange
  let e : L ≃ₐ[T] E := ι.equivFieldRange
  have : FiniteDimensional T E := Module.Finite.equiv e.toLinearEquiv
  have : IsGalois T E := IsGalois.of_algEquiv e
  let a := ρ.trans e.autCongr
  refine ⟨E, inferInstance, inferInstance, ?_, ⟨a.symm⟩⟩
  rintro _ ⟨W, P, hP, hW, τ, hτ, rfl⟩
  obtain ⟨g, hg⟩ := a.surjective (τ.val.restrictNormal E)
  by_cases hg1 : g = 1
  · rw [hg1, map_one] at hg
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      ((AlgEquiv.restrictNormal_eq_one_iff E τ.val).mp hg.symm)
  have hcomm (z : L) : ι (ρ g z) = τ.val (ι z) := by
    have he := AlgEquiv.restrictNormal_apply E τ.val (e z)
    rw [← hg] at he
    change (e.autCongr (ρ g) (e z) : M) = _ at he
    rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      AlgEquiv.symm_apply_apply] at he
    exact he
  obtain ⟨C, _, hholds, hcover⟩ := hcov g hg1
  obtain ⟨c, hc, hr⟩ := hcover P hP
  have hin := sub_mem_nonunits_comap ι.toRingHom (ρ g) τ.val hcomm W fun z hz =>
    (mem_inertiaSubgroup_iff_sub_mem_nonunits τ).mp hτ ⟨z, hz⟩
  exfalso
  apply (hholds c hc).not_inertial hr (W.comap ι.toRingHom)
  · intro t
    change ι (algebraMap T L t) ∈ W ↔ _
    rw [ι.commutes, hW]
  · intro z hz
    rw [← hρ]
    exact hin z hz

private theorem functionField_of_rational (e : T ≃ₐ[K] RatFunc K) :
    WeilCurves.FunctionField.IsFunctionField K T := by
  let t := e.symm RatFunc.X
  have ht : Transcendental K t := fun h =>
    RatFunc.transcendental_X (K := K) (by simpa [t] using h.algHom e.toAlgHom)
  have htop : K⟮t⟯ = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : e x ∈ K⟮(RatFunc.X : RatFunc K)⟯ := RatFunc.adjoin_X (K := K) ▸ trivial
    have he := (IntermediateField.mem_map (f := e.symm.toAlgHom)
      (S := K⟮(RatFunc.X : RatFunc K)⟯) (y := x)).mpr ⟨e x, hx, e.symm_apply_apply x⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at he
    exact he
  refine ⟨t, ht, ?_⟩
  rw [htop]
  exact Module.finite_of_finrank_eq_succ IntermediateField.finrank_top

end LineDescent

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
primes after base change (`AffOrbicurve.exists_comap_bc_eq`). We use a normal basis and
integral Bézout identities to reduce the descent to finite specialization
(`LineDescent.exists_finite_specialization`). -/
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
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k₀ K).injective
  have : WeilCurves.FunctionField.IsFunctionField K T :=
    LineDescent.functionField_of_rational hT.some
  choose up hup hu using RatFuncConstantExtension.existsUnique_place_above
    k₀ K T₀ T hT₀ hT hgen
  have hi : Function.Injective up := fun a b h =>
    Place.ext (funext fun x => (hup a x).symm.trans (by rw [h]; exact hup b x))
  let S₀ := up ⁻¹' S
  have hf : S₀.Finite := hS.preimage hi.injOn
  have he : up '' S₀ = S := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) fun P hP => ?_
    obtain ⟨P₀, hP₀⟩ := hSdef P hP
    have h := (hu P₀ P hP₀).symm
    exact ⟨P₀, show up P₀ ∈ S by rw [h]; exact hP, h⟩
  have ht : LineDescent.HasTable Gal(E/T) (up '' S₀) := by
    rw [he]
    exact LineDescent.hasTable_of_inertia hE
  obtain ⟨E₀, hfin, hgal, hfix, hgroup⟩ := LineDescent.exists_cover_of_table M₀
    (LineDescent.specialize_table k₀ K T₀ T hT₀ hT hgen up hup S₀ hf ht)
  exact ⟨S₀, E₀, hf, (Set.ncard_image_of_injective S₀ hi).symm.trans (congrArg Set.ncard he),
    hfin, hgal, hfix, hgroup⟩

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
