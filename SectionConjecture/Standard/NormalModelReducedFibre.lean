import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Standard.NormalModelRealize
import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme

/-!
# Reducedness of the special fibre of a normal model with unramified components

Let `O` be a discrete valuation ring with uniformizer `ϖ`, and `𝒳` a normal model over `O` of a
smooth projective curve with function field `F`, such that every component of the special fibre
has a valuation of ramification index `1`. This file proves what
`NormalModel.isReduced_fibre_residueField` (`NormalModelBaseChange.lean`) needs to show that the
special fibre `𝒳 ×_O κ(O)` is reduced, without depth or Serre's criterion:

* `ValuationSubring.maximalIdeal_eq_span_of_forall_exists_valuation_eq`: if every value on `F^×`
  of a valuation ring `v` of `F` over `O` is a value on `K^×`, then `ϖ` generates the maximal
  ideal of `v`;
* `NormalModel.maximalIdeal_stalk_eq_span_germ`: at a point of the special fibre whose local ring
  is a discrete valuation ring, that is, at the generic point of a component, `ϖ` generates the
  maximal ideal of the local ring;
* `NormalModel.isRadical_span_germ`: `ϖ` generates a radical ideal of every local ring of `𝒳`. If
  `rⁿ ∈ ϖ 𝒪_{𝒳,x}`, then `r / ϖ` lies in the local rings at the generizations of `x` that are
  discrete valuation rings, hence in `𝒪_{𝒳,x}`, a noetherian normal domain;
* `isReduced_specialFibre_of_isRadical_span_germ`: the special fibre of a scheme over a local ring
  with maximal ideal `(π)` is reduced if `π` generates a radical ideal of every local ring. The
  special fibre is the closed subscheme cut out by `π`, covered by the spectra of the quotients
  `Γ(U, 𝒪) ⧸ (π)` for the affine opens `U`.

The commutative algebra comes from the dependencies: openai/math has that a noetherian normal
domain is the intersection of its localizations that are discrete valuation rings, on schemes
(`AlgebraicGeometry.Scheme.generic_of_dvr`, from `OAI.NumberTheory.Transcendence.exists_dvr_pole`);
TauCeti has that the special fibre is the zero scheme of `π` (`TauCeti.specialFiberIsoSubscheme`)
and that its components are the points of codimension `1` in it
(`AlgebraicGeometry.Scheme.Hom.maximal_base_eq_closedPoint_iff`).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

/-- **A uniformizer of `O` is one of `v` if the ramification index is `1`.** Let `O ⊆ K` and
`v ⊆ F` be valuation rings, `F / K` a field extension, and `a : O → v` a ring map over `K → F`.
Let `ϖ` generate the maximal ideal of `O`, with `a ϖ` in the maximal ideal of `v`. If every value
of `v` on `F^×` is a value on `K^×`, then `a ϖ` generates the maximal ideal of `v`.

Proof. Let `u ≠ 0` be in the maximal ideal of `v`, and `c ∈ K` with `v(u) = v(c)`. Then `c ∈ O`,
since otherwise `c⁻¹` would lie in the maximal ideal of `O`, and `v(c) > 1`; and `c` is not a unit
of `O`, as `v(c) < 1`. So `c = ϖ d` with `d ∈ O`, `v(u) ≤ v(ϖ)` and `u / ϖ ∈ v`. -/
theorem ValuationSubring.maximalIdeal_eq_span_of_forall_exists_valuation_eq {K F : Type*}
    [Field K] [Field F] [Algebra K F] {O : ValuationSubring K} {v : ValuationSubring F}
    (a : O →+* v) (ha : ∀ o : O, (a o : F) = algebraMap K F o) {ϖ : O}
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) (hloc : a ϖ ∈ maximalIdeal v)
    (he : ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c)) :
    maximalIdeal v = Ideal.span {a ϖ} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hloc)
  intro u hu
  by_cases hu0 : u = 0
  · rw [hu0]
    exact Ideal.zero_mem _
  have hu0' : (u : F) ≠ 0 := fun h => hu0 (Subtype.ext h)
  obtain ⟨c, hc⟩ := he u hu0'
  have hvu : v.valuation u < 1 := (v.valuation_lt_one_iff u).mp hu
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact hu0' hc
  -- `a` maps the maximal ideal of `O` into that of `v`
  have hmax (o : O) (ho : o ∈ maximalIdeal O) : a o ∈ maximalIdeal v := by
    rw [hϖ, Ideal.mem_span_singleton] at ho
    obtain ⟨d, rfl⟩ := ho
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ hloc
  -- `c` lies in `O`: otherwise `c⁻¹` lies in the maximal ideal of `O`, and `v(c) > 1`
  have hcO : c ∈ O := by
    by_contra hcO
    have hci : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hcO
    have hcm : (⟨c⁻¹, hci⟩ : O) ∈ maximalIdeal O := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨w, hw⟩
      apply hcO
      have h1 : ((w⁻¹ : Oˣ) : O) * ⟨c⁻¹, hci⟩ = 1 := by rw [← hw, Units.inv_mul]
      have h2 : ((((w⁻¹ : Oˣ) : O) : K)) * c⁻¹ = 1 := congrArg Subtype.val h1
      have : (((w⁻¹ : Oˣ) : O) : K) = c := by
        rw [mul_inv_eq_one₀ (fun h => hc0 (by rw [h, map_zero]))] at h2
        exact h2
      exact this ▸ ((w⁻¹ : Oˣ) : O).2
    have h1 := (v.valuation_lt_one_iff _).mp (hmax _ hcm)
    rw [ha] at h1
    simp only [map_inv₀] at h1
    have h2 : 1 < v.valuation (algebraMap K F c) :=
      (inv_lt_one₀ ((Valuation.pos_iff _).mpr hc0)).mp h1
    rw [← hc] at h2
    exact absurd (v.valuation_le_one u) (not_le.mpr h2)
  -- and in its maximal ideal, as `v(c) < 1`
  have hcm : (⟨c, hcO⟩ : O) ∈ maximalIdeal O := by
    by_contra hcm
    have h1 : IsUnit (a ⟨c, hcO⟩) := ((mem_maximalIdeal _).not.mp hcm |> not_not.mp).map a
    rw [v.valuation_eq_one_iff, ha] at h1
    rw [← hc] at h1
    exact absurd h1 hvu.ne
  rw [hϖ, Ideal.mem_span_singleton] at hcm
  obtain ⟨d, hd⟩ := hcm
  have hcd : algebraMap K F c = (a ϖ : F) * (a d : F) := by
    rw [ha, ha, ← map_mul]
    exact congrArg _ (congrArg Subtype.val hd)
  have hϖ0 : (a ϖ : F) ≠ 0 := by
    intro h0
    rw [hcd, h0, zero_mul] at hc0
    exact hc0 rfl
  -- so `u / a ϖ` lies in `v`
  have hle : v.valuation (u / a ϖ : F) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr hϖ0), hc, hcd, map_mul]
    exact mul_le_of_le_one_right' (v.valuation_le_one (a d))
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨_, (v.valuation_le_one_iff _).mp hle⟩, Subtype.ext ?_⟩
  change (u / a ϖ : F) * a ϖ = u
  exact div_mul_cancel₀ _ hϖ0

/-- **The special fibre is reduced if a uniformizer generates radical ideals of the local rings.**
Let `R` be a local ring whose maximal ideal is generated by `π`, and `X` a scheme over `R`. If the
pullback of `π` generates a radical ideal of every local ring `𝒪_{X,x}`, then the special fibre
`X ×_R κ(R)` is reduced.

Proof. The special fibre is the closed subscheme of `X` cut out by `π`
(`TauCeti.specialFiberIsoSubscheme`), covered by the spectra of the rings `Γ(U, 𝒪_X) ⧸ (π)` for the
affine opens `U` (`Scheme.IdealSheafData.subschemeCover`). These are reduced: `(π)` is radical in
`Γ(U, 𝒪_X)`, since membership in an ideal of `Γ(U, 𝒪_X)` is tested in the local rings at the
points of `U` (`IsAffineOpen.mem_ideal_iff`). -/
theorem isReduced_specialFibre_of_isRadical_span_germ {R : Type*} [CommRing R] [IsLocalRing R]
    {X : Scheme} (toBase : X ⟶ Spec (.of R)) {π : R} (hπ : maximalIdeal R = Ideal.span {π})
    (h : ∀ x : X, (Ideal.span {X.presheaf.germ ⊤ x trivial
      (toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π))}).IsRadical) :
    IsReduced (pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))) := by
  let I := Scheme.IdealSheafData.ofIdealTop ((maximalIdeal R).map
    (toBase.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom))
  -- on an affine open `U`, the ideal of the special fibre is generated by `π`, and it is radical
  have hrad (U : X.affineOpens) : (I.ideal U).IsRadical := by
    have hI : I.ideal U = Ideal.span {X.presheaf.map (homOfLE le_top).op
        (toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π))} := by
      simp only [I, Scheme.IdealSheafData.ofIdealTop_ideal, hπ, Ideal.map_span,
        Set.image_singleton]
      rfl
    rw [hI]
    intro r hr
    obtain ⟨n, hn⟩ := hr
    rw [U.2.mem_ideal_iff]
    intro x hx
    rw [Ideal.map_span, Set.image_singleton, X.presheaf.germ_res_apply]
    refine h x ⟨n, ?_⟩
    have h' := Ideal.mem_map_of_mem (X.presheaf.germ U x hx).hom hn
    rwa [Ideal.map_span, Set.image_singleton, X.presheaf.germ_res_apply, map_pow] at h'
  have hU (U : X.affineOpens) : IsReduced (I.subschemeCover.openCover.X U) := by
    have : _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (hrad U)
    exact (inferInstance : IsReduced (Spec (.of (Γ(X, U) ⧸ I.ideal U))))
  have hI : IsReduced I.subscheme := @IsReduced.of_openCover _ I.subschemeCover.openCover hU
  -- the special fibre is the closed subscheme cut out by `π`
  exact (@isReduced_of_isOpenImmersion _ _ (TauCeti.specialFiberIsoSubscheme R toBase).hom _ hI :)

namespace SmoothProjCurve.NormalModel

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- **At the generic point of a component of ramification index `1`, a uniformizer of `O` is one
of the local ring.** Let `𝒳` be a normal model over the discrete valuation ring `O` such that every
component of the special fibre has a valuation `v` with ramification index `1`: every value of `v`
on `F^×` is a value on `K^×`. Let `ϖ` generate the maximal ideal of `O`, and `y` a point of `𝒳`
whose local ring is a discrete valuation ring and contains the pullback of `ϖ` in its maximal
ideal. Then the pullback of `ϖ` generates the maximal ideal of `𝒪_{𝒳,y}`.

Proof. `y` lies on the special fibre and has codimension `1`, so it is the generic point of a
component (`AlgebraicGeometry.Scheme.Hom.maximal_base_eq_closedPoint_iff`), and `𝒪_{𝒳,y} ≅ v`
over `O → K → F`. Conclude by `ValuationSubring.maximalIdeal_eq_span_of_forall_exists_valuation_eq`.
-/
theorem maximalIdeal_stalk_eq_span_germ [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver)
    (he : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ v, 𝒳.IsComponentValuation η v ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c))
    {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ}) (y : 𝒳.sch.left)
    [IsDiscreteValuationRing (𝒳.sch.left.presheaf.stalk y)]
    (hy : 𝒳.sch.left.presheaf.germ ⊤ y trivial
      (𝒳.sch.hom.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ)) ∈ maximalIdeal _) :
    maximalIdeal (𝒳.sch.left.presheaf.stalk y) = Ideal.span {𝒳.sch.left.presheaf.germ ⊤ y trivial
      (𝒳.sch.hom.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hy)
  have : IsLocallyNoetherian 𝒳.sch.left := LocallyOfFiniteType.isLocallyNoetherian 𝒳.sch.hom
  have hR : maximalIdeal O ≠ ⊥ := IsDiscreteValuationRing.not_a_field O
  have hϖm : ϖ ∈ maximalIdeal O := hϖ ▸ Ideal.mem_span_singleton_self ϖ
  have hϖ0 : ϖ ≠ 0 := fun h => hR (by rw [hϖ, h, Ideal.span_singleton_eq_bot.mpr rfl])
  have hη := 𝒳.sch.hom.base_genericPoint_ne_closedPoint hR
  -- `y` lies over the closed point
  have hπy : 𝒳.sch.hom y = closedPoint O := by
    rw [𝒳.sch.hom.base_eq_closedPoint_iff_mem_zeroLocus hϖm hϖ0, Scheme.zeroLocus_singleton,
      Set.mem_compl_iff, SetLike.mem_coe, Scheme.mem_basicOpen_top]
    exact (mem_maximalIdeal _).mp hy
  -- `y` has codimension `1`, so it is the generic point of a component of the special fibre
  have hcoh : Order.coheight y = 1 := by
    have h := ringKrullDim_stalk_eq_coheight y
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h
    exact_mod_cast h.symm
  have hmax := (𝒳.sch.hom.maximal_base_eq_closedPoint_iff hR hη).mpr ⟨hπy, hcoh⟩
  have hcomp : 𝒳.IsComponentPoint y :=
    ⟨hπy, fun x hx hxy => (hxy.antisymm (hmax.2 hx hxy)).eq⟩
  obtain ⟨v, ⟨-, φ, hφ, rfl, hiso⟩, hram⟩ := he _ hcomp
  -- `𝒪_{𝒳,y} → v` is bijective
  have : IsIso (Scheme.stalkClosedPointTo φ) := by
    unfold Scheme.stalkClosedPointTo
    infer_instance
  have hbij : Function.Bijective (Scheme.stalkClosedPointTo φ).hom :=
    ConcreteCategory.bijective_of_isIso _
  -- `O → 𝒪_{𝒳,y} → v → F` is `O → K → F`
  have key : CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K)) =
      (Scheme.ΓSpecIso (.of O)).inv ≫ 𝒳.sch.hom.appTop ≫ 𝒳.sch.left.presheaf.germ ⊤ _ trivial ≫
        Scheme.stalkClosedPointTo φ ≫ CommRingCat.ofHom (algebraMap v F) := by
    apply Spec.map_injective
    rw [← 𝒳.genericPoint_comp_hom η, ← hφ]
    simp only [Spec.map_comp, Category.assoc]
    rw [← Scheme.fromSpecStalk_toSpecΓ_assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk_assoc,
      ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let a : O →+* v := ((Scheme.ΓSpecIso (.of O)).inv ≫ 𝒳.sch.hom.appTop ≫
    𝒳.sch.left.presheaf.germ ⊤ _ trivial ≫ Scheme.stalkClosedPointTo φ).hom
  have ha (o : O) : (a o : F) = algebraMap K F o := by
    have h := congrArg (fun f => f.hom o) key
    simp only [CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_comp] at h
    exact h.symm
  have hloc : a ϖ ∈ maximalIdeal v := fun hu =>
    (mem_maximalIdeal _).mp hy (isUnit_of_map_unit (Scheme.stalkClosedPointTo φ).hom _ hu)
  have hV := (ValuationSubring.maximalIdeal_eq_span_of_forall_exists_valuation_eq a ha hϖ hloc
    hram).le
  -- transport back along `𝒪_{𝒳,y} ≅ v`
  intro m hm
  have hm' : (Scheme.stalkClosedPointTo φ).hom m ∈ maximalIdeal v := fun hu =>
    (mem_maximalIdeal _).mp hm (isUnit_of_map_unit (Scheme.stalkClosedPointTo φ).hom _ hu)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hV hm')
  obtain ⟨b', rfl⟩ := hbij.2 b
  refine Ideal.mem_span_singleton'.mpr ⟨b', hbij.1 ?_⟩
  rw [map_mul, ← hb]
  rfl

/-- **A uniformizer generates a radical ideal of every local ring of `𝒳`**, if every component of
the special fibre has ramification index `1`. Let `𝒳` be a normal model over the discrete valuation
ring `O` such that every component of the special fibre has a valuation `v` with ramification index
`1`, and `ϖ` generate the maximal ideal of `O`. Then the pullback of `ϖ` generates a radical ideal
of `𝒪_{𝒳,x}`, for every point `x` of `𝒳`.

Proof. Let `rⁿ ∈ ϖ 𝒪_{𝒳,x}`. The element `r / ϖ` of the function field lies in `𝒪_{𝒳,y}` for every
generization `y` of `x` whose local ring is a discrete valuation ring: if `ϖ` is not a unit there,
it generates the maximal ideal (`NormalModel.maximalIdeal_stalk_eq_span_germ`), which contains `rⁿ`,
hence `r`. As `𝒪_{𝒳,x}` is noetherian and normal, `r / ϖ` lies in `𝒪_{𝒳,x}`, and `r` in `(ϖ)`
(`AlgebraicGeometry.Scheme.generic_of_dvr`; a noetherian normal domain is the intersection of its
localizations at primes of height `1`: The Stacks Project, Lemma 10.157.6 (Tag 031T)). -/
theorem isRadical_span_germ [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver)
    (he : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ v, 𝒳.IsComponentValuation η v ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c))
    {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ}) (x : 𝒳.sch.left) :
    (Ideal.span {𝒳.sch.left.presheaf.germ ⊤ x trivial
      (𝒳.sch.hom.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))}).IsRadical := by
  have : IsLocallyNoetherian 𝒳.sch.left := LocallyOfFiniteType.isLocallyNoetherian 𝒳.sch.hom
  have hR : maximalIdeal O ≠ ⊥ := IsDiscreteValuationRing.not_a_field O
  have hϖm : ϖ ∈ maximalIdeal O := hϖ ▸ Ideal.mem_span_singleton_self ϖ
  have hϖ0 : ϖ ≠ 0 := fun h => hR (by rw [hϖ, h, Ideal.span_singleton_eq_bot.mpr rfl])
  have hT0 := 𝒳.sch.hom.appTop_ΓSpecIso_inv_ne_zero
    (𝒳.sch.hom.base_genericPoint_ne_closedPoint hR) hϖm hϖ0
  set T := 𝒳.sch.hom.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ) with hT
  -- the maps `𝒪_{𝒳,y} → K(𝒳)`
  let j (y : 𝒳.sch.left) : 𝒳.sch.left.presheaf.stalk y →+* 𝒳.sch.left.functionField :=
    (𝒳.sch.left.presheaf.stalkSpecializes (_root_.genericPoint_specializes y)).hom
  have hj (y : 𝒳.sch.left) : Function.Injective (j y) := 𝒳.sch.left.generizationOs_injective _
  have ht0 (y : 𝒳.sch.left) : j y (𝒳.sch.left.presheaf.germ ⊤ y trivial T) ≠ 0 :=
    (map_ne_zero_iff _ (hj y)).mpr fun h =>
      hT0 (germ_injective_of_isIntegral _ (U := ⊤) y trivial (h.trans (map_zero _).symm))
  have hgen {y z : 𝒳.sch.left} (h : z ⤳ y) :
      (𝒳.sch.left.presheaf.stalkSpecializes h).hom (𝒳.sch.left.presheaf.germ ⊤ y trivial T) =
        𝒳.sch.left.presheaf.germ ⊤ z trivial T :=
    𝒳.sch.left.presheaf.germ_stalkSpecializes_apply (U := ⊤) trivial h T
  have hjj {y z : 𝒳.sch.left} (h : z ⤳ y) (r : 𝒳.sch.left.presheaf.stalk y) :
      j y r = j z ((𝒳.sch.left.presheaf.stalkSpecializes h).hom r) :=
    𝒳.sch.left.generizationOs_trans h _ r
  intro r hr
  obtain ⟨n, hn⟩ := hr
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
  have : IsNoetherianRing (𝒳.sch.left.Os x) :=
    inferInstanceAs (IsNoetherianRing (𝒳.sch.left.presheaf.stalk x))
  have : IsIntegrallyClosed (𝒳.sch.left.Os x) :=
    inferInstanceAs (IsIntegrallyClosed (𝒳.sch.left.presheaf.stalk x))
  -- `r / ϖ` lies in `𝒪_{𝒳,y}` for every generization `y` of `x` with a discrete valuation ring
  have hf : j x r / j x (𝒳.sch.left.presheaf.germ ⊤ x trivial T) ∈ Set.range (j x) := by
    refine 𝒳.sch.left.generic_of_dvr _ x fun y hyx hdvr => ?_
    change _ ∈ Set.range (j y)
    have : IsDiscreteValuationRing (𝒳.sch.left.presheaf.stalk y) := hdvr
    rw [hjj hyx r, hjj hyx, hgen hyx]
    by_cases hu : IsUnit (𝒳.sch.left.presheaf.germ ⊤ y trivial T)
    · obtain ⟨u, hu⟩ := hu
      rw [← hu]
      refine ⟨(𝒳.sch.left.presheaf.stalkSpecializes hyx).hom r * ↑u⁻¹, ?_⟩
      rw [map_mul, eq_div_iff ((u.isUnit.map (j y)).ne_zero), mul_assoc, ← map_mul,
        Units.inv_mul, map_one, mul_one]
    · have hty : 𝒳.sch.left.presheaf.germ ⊤ y trivial T ∈
          maximalIdeal (𝒳.sch.left.presheaf.stalk y) :=
        (mem_maximalIdeal _).mpr hu
      have hU := (maximalIdeal_stalk_eq_span_germ 𝒳 η he hϖ y hty).le
      rw [← hT] at hU
      have hry : (𝒳.sch.left.presheaf.stalkSpecializes hyx).hom r ∈
          maximalIdeal (𝒳.sch.left.presheaf.stalk y) := by
        refine (maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem n ?_
        rw [← map_pow, ← hc, map_mul, hgen hyx]
        exact Ideal.mul_mem_left _ _ hty
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hU hry)
      exact ⟨b, by rw [← hb, map_mul, mul_div_cancel_right₀ _ (ht0 y)]⟩
  obtain ⟨b, hb⟩ := hf
  refine Ideal.mem_span_singleton'.mpr ⟨b, hj x ?_⟩
  rw [map_mul, hb, div_mul_cancel₀ _ (ht0 x)]

end SmoothProjCurve.NormalModel

end SectionConjecture
