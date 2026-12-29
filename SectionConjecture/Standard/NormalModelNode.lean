import SectionConjecture.Standard.NodeAutomorphism
import SectionConjecture.Standard.NodeCompletion
import SectionConjecture.Standard.NodeLocalRing

/-!
# The invariant valuation at a node of a semistable model

Let `v ≠ v'` be the valuations of two components of a semistable normal model that have exactly one
common point `y`. An automorphism of the function field that preserves the constants, `O`, the set
of components and the pair `{v, v'}` preserves the local ring at `y` (`centre_comap_symm` and
`exists_mul_eq_of_automorphism`). The invariant valuation of that local ring
(`NodeMiddle.IsNode.exists_invariant`) is therefore invariant under all these automorphisms:
`exists_invariant_valuation_of_node`. Compare Pop–Stix, arXiv:1111.1354v1, §5.2, p. 20.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve.NormalModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TensorProduct

variable {K : Type} [Field K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  {X : SmoothProjCurve K} {F : Type} [Field F] [Algebra K F]

omit [IsDiscreteValuationRing O] in
/-- The centre of a valuation ring over `O` lies in the special fibre. -/
theorem base_centre (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver) {w : ValuationSubring F}
    (hw : w.comap (algebraMap K F) = O) {l : Spec (.of w) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η) :
    𝒳.sch.hom.base (l (closedPoint w)) = closedPoint O := by
  have := FundamentalInequality.isLocalHom_toMap hw
  have h := congrArg (fun f => f.base (closedPoint w)) (𝒳.comp_hom_eq η hw hl)
  exact h.trans (IsLocalRing.comap_closedPoint (FundamentalInequality.toMap hw))

/-- If `σ` permutes the component valuations and the pair `{v, v'}`, and the components of `v` and
`v'` have only the closed point `y` in common, then the centre of `σ(w)` is `y` for every valuation
ring `w` over `O` centred at `y`. -/
theorem centre_comap_symm (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (hη : Flat η.left ∧ Mono η.left) {v v' w : ValuationSubring F} {ξ ξ' y : 𝒳.sch.left}
    (hv : 𝒳.IsComponentValuation η v ξ) (hv' : 𝒳.IsComponentValuation η v' ξ')
    (hvO : v.comap (algebraMap K F) = O) (hvO' : v'.comap (algebraMap K F) = O)
    (hξ : ξ ⤳ y) (hξ' : ξ' ⤳ y) (hy : IsClosed {y}) (hyO : 𝒳.sch.hom.base y = closedPoint O)
    (hmeet : ∀ z, ξ ⤳ z → ξ' ⤳ z → z = y) (hwO : w.comap (algebraMap K F) = O)
    {l : Spec (.of w) ⟶ 𝒳.sch.left}
    (hl : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η)
    (hly : l (closedPoint w) = y) (σ : F ≃+* F) (τ : K ≃+* K)
    (hτ : ∀ a, σ (algebraMap K F a) = algebraMap K F (τ a)) (hO : ∀ a, τ a ∈ O ↔ a ∈ O)
    (hcomp : ∀ v, (∃ ξ, 𝒳.IsComponentValuation η v ξ) →
      ∃ ξ, 𝒳.IsComponentValuation η (v.comap (σ : F →+* F)) ξ)
    (hσ : ∀ u, u = v ∨ u = v' → u.comap (σ : F →+* F) = v ∨ u.comap (σ : F →+* F) = v')
    (hne : v ≠ v') : (w.comap (σ.symm : F →+* F)).comap (algebraMap K F) = O ∧
      ∃ l' : Spec (.of (w.comap (σ.symm : F →+* F))) ⟶ 𝒳.sch.left,
        Spec.map (CommRingCat.ofHom (algebraMap (w.comap (σ.symm : F →+* F)) F)) ≫ l' =
          𝒳.genericPoint η ∧ l' (closedPoint (w.comap (σ.symm : F →+* F))) = y := by
  obtain ⟨S, _, _, ι, j, p, h, rfl⟩ := 𝒳.exists_chart η hη y
  obtain ⟨hSw, hpw⟩ := h.of_centre l hl hly.symm
  let w' := w.comap (σ.symm : F →+* F)
  have hww' : w'.comap (σ : F →+* F) = w := by
    rw [ValuationSubring.comap_comap, RingEquiv.symm_comp]
    rfl
  have hwO' : w'.comap (algebraMap K F) = O := by
    ext a
    change σ.symm (algebraMap K F a) ∈ w ↔ _
    have h1 : σ.symm (algebraMap K F a) = algebraMap K F (τ.symm a) := by
      rw [RingEquiv.symm_apply_eq, hτ, τ.apply_symm_apply]
    rw [h1, ← ValuationSubring.mem_comap, hwO, ← hO, τ.apply_symm_apply]
  obtain ⟨l', hl'⟩ := 𝒳.exists_centre η hwO'
  refine ⟨hwO', l', hl', ?_⟩
  have hyO' := 𝒳.base_centre η hwO' hl'
  have hcl : IsClosed {l' (closedPoint w')} := by
    by_contra hncl
    obtain ⟨ζ, hζ⟩ := hcomp w' ⟨_, 𝒳.isComponentValuation_of_centre η hη hl'
      ((𝒳.isComponentPoint_iff_not_isClosed _ hyO').mpr hncl)⟩
    rw [hww'] at hζ
    have h1 := hζ.centre_eq hwO hl
    exact (𝒳.isComponentPoint_iff_not_isClosed _ hyO).mp (hly ▸ h1 ▸ hζ.1) hy
  obtain ⟨S', _, _, ι', j', p', h', hp'⟩ := 𝒳.exists_chart η hη (l' (closedPoint w'))
  obtain ⟨hSw', hpw'⟩ := h'.of_centre l' hl' hp'
  rw [← hp'] at hcl hyO' ⊢
  have key := 𝒳.exists_mul_eq_of_automorphism η hη σ τ hτ hO hcomp h h' hy hcl hyO hyO'
    (w := w') (by rwa [hww']) (by rwa [hww']) hSw' hpw'
  -- a component through `ι p` is mapped to a component through `ι' p'`
  have hspec {u u₂ : ValuationSubring F} {ζ ζ₂ : 𝒳.sch.left} (hu : 𝒳.IsComponentValuation η u ζ)
      (huO : u.comap (algebraMap K F) = O) (hu₂ : 𝒳.IsComponentValuation η u₂ ζ₂)
      (hζ₂ : ζ₂ ⤳ ι p) (huu : u = u₂.comap (σ.symm : F →+* F)) : ζ ⤳ ι' p' := by
    have := h.isOpenImmersion
    obtain ⟨-, φ₂, hφ₂, hζφ, -⟩ := hu₂
    obtain ⟨r₂, hr₂⟩ : ζ₂ ∈ Set.range ι :=
      hζ₂.mem_open ι.isOpenEmbedding.isOpen_range ⟨p, rfl⟩
    obtain ⟨hS₂, hr₂'⟩ := h.of_centre φ₂ hφ₂ (hr₂.trans hζφ.symm)
    have hr₂p : r₂.asIdeal ≤ p.asIdeal := h.specializes_iff.mp (hr₂ ▸ hζ₂)
    have hone {s : S} (hs : s ∉ p.asIdeal) : u₂.valuation (j s) = 1 :=
      ((u₂.valuation_le_one_iff _).mpr (hS₂ s)).antisymm
        (not_lt.mp fun h => hs (hr₂p ((hr₂' s).mp h)))
    have hS'u (x : S') : j' x ∈ u := by
      obtain ⟨a, s, hs, hx⟩ := key x
      rw [huu]
      change σ.symm (j' x) ∈ u₂
      rw [← u₂.valuation_le_one_iff]
      have h1 := congrArg u₂.valuation hx
      rw [map_mul, hone hs, mul_one] at h1
      rw [h1]
      exact (u₂.valuation_le_one_iff _).mpr (hS₂ a)
    obtain ⟨r, hr⟩ := Chart.exists_prime hS'u
    obtain ⟨-, φ, hφ, hφζ, -⟩ := hu
    have h1 := h'.centre_eq huO hS'u hr hφ
    rw [← hφζ]
    change φ (closedPoint u) ⤳ _
    rw [h1, h'.specializes_iff]
    intro x hx
    by_contra hxp
    obtain ⟨a, s, hs, hxs⟩ := key x
    have h2 : u₂.valuation (σ.symm (j' x)) < 1 := by
      have h3 := (hr x).mpr hx
      rwa [huu, NodeMiddle.valuation_comap_lt_one_iff] at h3
    have hwone {s : S} (hs : s ∉ p.asIdeal) : w.valuation (j s) = 1 :=
      ((w.valuation_le_one_iff _).mpr (hSw s)).antisymm (not_lt.mp ((hpw s).not.mpr hs))
    have h4 : ¬ w.valuation (σ.symm (j' x)) < 1 := by
      have h5 := (hpw' x).not.mpr hxp
      rwa [NodeMiddle.valuation_comap_lt_one_iff] at h5
    have ha : a ∉ p.asIdeal := by
      rw [← hpw, ← hxs, map_mul, hwone hs, mul_one]
      exact h4
    have h6 := congrArg u₂.valuation hxs
    rw [map_mul, hone hs, hone ha, mul_one] at h6
    exact h2.ne h6
  have hinj {a b : ValuationSubring F} (hab : a.comap (σ : F →+* F) = b) :
      b.comap (σ.symm : F →+* F) = a := by
    rw [← hab, ValuationSubring.comap_comap, RingEquiv.comp_symm]
    rfl
  have hcases : (v = v.comap (σ.symm : F →+* F) ∧ v' = v'.comap (σ.symm : F →+* F)) ∨
      (v = v'.comap (σ.symm : F →+* F) ∧ v' = v.comap (σ.symm : F →+* F)) := by
    rcases hσ v (.inl rfl) with h1 | h1 <;> rcases hσ v' (.inr rfl) with h2 | h2
    · exact absurd ((hinj h1).symm.trans (hinj h2)) hne
    · exact .inl ⟨(hinj h1).symm, (hinj h2).symm⟩
    · exact .inr ⟨(hinj h1).symm, (hinj h2).symm⟩
    · exact absurd ((hinj h1).symm.trans (hinj h2)) hne
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hmeet _ (hspec hv hvO hv hξ h1) (hspec hv' hvO' hv' hξ' h2)
  · exact hmeet _ (hspec hv hvO hv' hξ' h1) (hspec hv' hvO' hv hξ h2)

omit [IsDiscreteValuationRing O] in
/-- Let `A` be the local ring at a point of a component with valuation `v`. The nonunits of `v` in
`A` are a minimal prime ideal over the uniformizer `ϖ`. -/
theorem exists_minimalPrimes {𝒳 : X.NormalModel O} {η : SAV.spec K F ⟶ X.toOver}
    {S : Type} [CommRing S] [Algebra O S] {ι : Spec (.of S) ⟶ 𝒳.sch.left} {j : S →+* F}
    (h : Chart 𝒳 η S ι j) (p : PrimeSpectrum S) {A : Type} [CommRing A] [Algebra S A]
    [IsLocalization.AtPrime A p.asIdeal] [Algebra A F]
    (hA : ∀ s, algebraMap A F (algebraMap S A s) = j s) {ϖ : O}
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) {v : ValuationSubring F} {ξ : 𝒳.sch.left}
    (hv : 𝒳.IsComponentValuation η v ξ) (hξ : ξ ⤳ ι p) :
    ∃ P ∈ (Ideal.span {algebraMap S A (algebraMap O S ϖ)}).minimalPrimes,
      ∀ a, a ∈ P ↔ v.valuation (algebraMap A F a) < 1 := by
  have := h.isOpenImmersion
  obtain ⟨hξc, φ, hφ, hφξ, -⟩ := hv
  obtain ⟨r, hr⟩ : ξ ∈ Set.range ι := hξ.mem_open ι.isOpenEmbedding.isOpen_range ⟨p, rfl⟩
  obtain ⟨hSv, hrv⟩ := h.of_centre φ hφ (hr.trans hφξ.symm)
  have hrp : r.asIdeal ≤ p.asIdeal := h.specializes_iff.mp (hr ▸ hξ)
  have hAv (a : A) : algebraMap A F a ∈ v := by
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl a
    have h1 : v.valuation (j s) = 1 := ((v.valuation_le_one_iff _).mpr (hSv s)).antisymm
      (not_lt.mp fun h => s.2 (hrp ((hrv s).mp h)))
    have h2 := congrArg (fun a => v.valuation (algebraMap A F a)) (IsLocalization.mk'_spec A b s)
    simp only [map_mul, hA, h1, mul_one] at h2
    rw [← v.valuation_le_one_iff, h2, v.valuation_le_one_iff]
    exact hSv b
  let i : A →+* v := (algebraMap A F).codRestrict v.toSubring hAv
  let P : Ideal A := (maximalIdeal v).comap i
  have hP (a : A) : a ∈ P ↔ v.valuation (algebraMap A F a) < 1 := v.valuation_lt_one_iff (i a)
  refine ⟨P, ⟨⟨inferInstance, ?_⟩, fun q hq hqP => ?_⟩, hP⟩
  · rw [Ideal.span_singleton_le_iff_mem, hP, hA, hrv]
    refine h.base_eq_iff.mp (by rw [hr]; exact hξc.1) ϖ ?_
    rw [hϖ]
    exact Ideal.mem_span_singleton_self ϖ
  · have hqp := hq.1
    let q₀ : PrimeSpectrum S := ⟨q.comap (algebraMap S A), inferInstance⟩
    have h1 : ι q₀ = ι r := by
      rw [hr]
      refine hξc.2 _ (h.base_eq_iff.mpr fun o ho => ?_) ?_
      · rw [hϖ] at ho
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ho
        change algebraMap S A (algebraMap O S (ϖ * b)) ∈ q
        rw [map_mul, map_mul]
        exact q.mul_mem_right _ (hq.2 (Ideal.mem_span_singleton_self _))
      · rw [← hr]
        refine h.specializes_iff.mpr fun s hs => ?_
        rw [← hrv, ← hA, ← hP]
        exact hqP hs
    have h2 : q₀ = r := ι.isOpenEmbedding.injective h1
    intro a ha
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl a
    have h3 : algebraMap S A b ∈ q := by
      have h4 : algebraMap S A b ∈ P := by
        rw [← IsLocalization.mk'_spec A b s]
        exact P.mul_mem_right _ ha
      rw [hP, hA, hrv, ← h2] at h4
      exact h4
    rw [← IsLocalization.mk'_spec A b s] at h3
    exact (hqp.mem_or_mem h3).resolve_right fun h4 =>
      hqp.ne_top (Ideal.eq_top_of_isUnit_mem _ h4 (IsLocalization.map_units A s))

/-- **The invariant valuation at a node of a semistable model.** Let `v ≠ v'` be the valuations of
two components of a semistable normal model whose only common point is the centre of `w`. Some
valuation ring of the function field over `O` is preserved by all automorphisms that preserve the
constants, `O`, the set of components (in both directions) and the pair `{v, v'}`.

This assembles the descent of the node, the automorphism comparison of local rings and the
local invariant valuation. It supplies the valuation at the fixed node in Pop–Stix,
arXiv:1111.1354v1, §5.2, whose fixed-point lifting is proved by Lemmas 32 and 33. -/
theorem exists_invariant_valuation_of_node (𝒳 : X.NormalModel O)
    (h𝒳 : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : O →+* κ), RingHom.ker φ = maximalIdeal O →
      ∀ x : (𝒳.fibre φ).X, IsClosed {x} →
        let R := (𝒳.fibre φ).X.presheaf.stalk x
        Nonempty (AdicCompletion (maximalIdeal R) R ≃+* PowerSeries κ) ∨
          Nonempty (AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries (Fin 2) κ ⧸
            Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)}))
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    {v v' w : ValuationSubring F} (hne : v ≠ v') {ξ ξ' : 𝒳.sch.left}
    (hv : 𝒳.IsComponentValuation η v ξ) (hv' : 𝒳.IsComponentValuation η v' ξ')
    (hvO : v.comap (algebraMap K F) = O) (hvO' : v'.comap (algebraMap K F) = O)
    (l : Spec (.of w) ⟶ 𝒳.sch.left)
    (hl : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η)
    (hξ : ξ ⤳ l (closedPoint w)) (hξ' : ξ' ⤳ l (closedPoint w))
    (hmeet : ∀ z, ξ ⤳ z → ξ' ⤳ z → z = l (closedPoint w)) :
    ∃ R : ValuationSubring F, R.comap (algebraMap K F) = O ∧
      ∀ (σ : F ≃+* F) (τ : K ≃+* K), (∀ a, σ (algebraMap K F a) = algebraMap K F (τ a)) →
        (∀ a, τ a ∈ O ↔ a ∈ O) →
        (∀ v, (∃ ξ, 𝒳.IsComponentValuation η v ξ) →
          ∃ ξ, 𝒳.IsComponentValuation η (v.comap (σ : F →+* F)) ξ) →
        (∀ v, (∃ ξ, 𝒳.IsComponentValuation η v ξ) →
          ∃ ξ, 𝒳.IsComponentValuation η (v.comap (σ.symm : F →+* F)) ξ) →
        (∀ u, u = v ∨ u = v' → u.comap (σ : F →+* F) = v ∨ u.comap (σ : F →+* F) = v') →
        R.comap (σ : F →+* F) = R := by
  obtain ⟨S, _, _, ι, j, p, h, hp⟩ := 𝒳.exists_chart η hη (l (closedPoint w))
  obtain ⟨hSw, hpw⟩ := h.of_centre l hl hp
  -- the centre is a closed point of the special fibre
  have hyO : 𝒳.sch.hom.base (l (closedPoint w)) = closedPoint O := by
    have h1 := hξ.map 𝒳.sch.hom.continuous
    rw [show 𝒳.sch.hom ξ = closedPoint O from hv.1.1] at h1
    exact (isClosed_singleton_closedPoint O).stableUnderSpecialization h1 rfl
  have heq (hξξ : ξ = ξ') : v = v' := by
    obtain ⟨-, φ, hφ, hφξ, -⟩ := hv
    exact hv'.eq_of_center 𝒳 φ hφ (hφξ.trans hξξ)
  have hy : IsClosed {l (closedPoint w)} := by
    by_contra hncl
    have h1 := (𝒳.isComponentPoint_iff_not_isClosed _ hyO).mpr hncl
    exact hne (heq ((h1.2 ξ hv.1.1 hξ).trans (h1.2 ξ' hv'.1.1 hξ').symm))
  have hpO := h.base_eq_iff.mp (hp ▸ hyO)
  have hwO : w.comap (algebraMap K F) = O := comap_eq_of_dominates
    (fun o => h.apply_algebraMap o ▸ hSw _)
    fun o ho => h.apply_algebraMap o ▸ (hpw _).mpr (hpO o ho)
  -- the local ring at the centre
  have := h.finiteType
  have := h.isIntegrallyClosed p.asIdeal
  have hpm := h.isMaximal (hp ▸ hy)
  have hS : IsDomain S := h.injective.isDomain j
  have hSn : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing O S
  let : Algebra S F := j.toAlgebra
  have : FaithfulSMul S F := (faithfulSMul_iff_algebraMap_injective S F).mpr h.injective
  have hfr : IsFractionRing S F := IsFractionRing.of_field S F fun x => by
    obtain ⟨f, g, -, hx⟩ := h.exists_div x
    exact ⟨f, g, hx⟩
  let A := Localization.AtPrime p.asIdeal
  have hAn : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl A inferInstance
  have hu (s : p.asIdeal.primeCompl) : IsUnit (j s) := by
    refine isUnit_iff_ne_zero.mpr fun h0 => s.2 ?_
    rw [(map_eq_zero_iff j h.injective).mp h0]
    exact zero_mem _
  let : Algebra A F := (IsLocalization.lift hu).toAlgebra
  have hA (s : S) : algebraMap A F (algebraMap S A s) = j s := IsLocalization.lift_eq hu s
  have : IsScalarTower S A F := .of_algebraMap_eq fun s => (hA s).symm
  have : IsFractionRing A F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.asIdeal.primeCompl A F
  have hAinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖm := hϖ.maximalIdeal_eq
  obtain ⟨P, hP, hPv⟩ := exists_minimalPrimes h p (A := A) hA hϖm hv (hp ▸ hξ)
  obtain ⟨Q, hQ, hQv⟩ := exists_minimalPrimes h p (A := A) hA hϖm hv' (hp ▸ hξ')
  have hPQ : P ≠ Q := by
    intro hPQ
    refine hne (heq ?_)
    have := h.isOpenImmersion
    have key {v : ValuationSubring F} {ξ : 𝒳.sch.left} (hv : 𝒳.IsComponentValuation η v ξ)
        (hξ : ξ ⤳ ι p) : ∃ r : PrimeSpectrum S, ι r = ξ ∧
          ∀ s, v.valuation (j s) < 1 ↔ s ∈ r.asIdeal := by
      obtain ⟨-, φ, hφ, hφξ, -⟩ := hv
      obtain ⟨r, hr⟩ : ξ ∈ Set.range ι := hξ.mem_open ι.isOpenEmbedding.isOpen_range ⟨p, rfl⟩
      exact ⟨r, hr, (h.of_centre φ hφ (hr.trans hφξ.symm)).2⟩
    obtain ⟨r, rfl, hr⟩ := key hv (hp ▸ hξ)
    obtain ⟨r', rfl, hr'⟩ := key hv' (hp ▸ hξ')
    congr 1
    refine PrimeSpectrum.ext (Ideal.ext fun s => ?_)
    rw [← hr, ← hr', ← hA, ← hPv, ← hQv, hPQ]
  have hN : NodeMiddle.IsNode (algebraMap S A (algebraMap O S ϖ)) P Q := by
    refine NodeMiddle.isNode_of_chart hϖm p.asIdeal (hpO ϖ hϖ.not_isUnit) ?_ ?_ hP hQ hPQ
    · intro h0
      have h1 := congrArg (algebraMap A F) h0
      rw [hA, h.apply_algebraMap, map_zero, map_eq_zero] at h1
      exact hϖ.ne_zero (Subtype.ext h1)
    · intro κ _ _ _ hκ 𝔫 h𝔫 hrat
      have := h.isOpenImmersion
      obtain ⟨x, hx, ⟨e⟩⟩ :=
        NodeCompletion.exists_stalk_ringEquiv (κ := κ) 𝒳.sch.hom ι h.comp_hom 𝔫 hrat
      exact ⟨_, _, inferInstance, ⟨e⟩, h𝒳 κ (algebraMap O κ) hκ x hx⟩
  obtain ⟨R, hR, hinv⟩ := hN.exists_invariant (M := F)
  have hAO (o : O) : algebraMap A F (algebraMap S A (algebraMap O S o)) = algebraMap K F o := by
    rw [hA, h.apply_algebraMap]
  refine ⟨R, comap_eq_of_dominates (fun o => ?_) (fun o ho => ?_), ?_⟩
  · rw [← hAO, ← R.valuation_le_one_iff]
    exact hR.1 _
  · rw [← hAO]
    exact hR.2 _ ((IsLocalization.AtPrime.under_maximalIdeal A p.asIdeal).ge (hpO o ho))
  intro σ τ hτ hO hcomp hcomp' hσ
  obtain ⟨hwO', l', hl', hly'⟩ := 𝒳.centre_comap_symm η hη hv hv' hvO hvO' hξ hξ' hy hyO hmeet hwO
    hl rfl σ τ hτ hO hcomp hσ hne
  obtain ⟨hSw', hpw'⟩ := h.of_centre l' hl' (hp.trans hly'.symm)
  have hyp : IsClosed {ι p} := hp ▸ hy
  have hypO : 𝒳.sch.hom.base (ι p) = closedPoint O := hp ▸ hyO
  have hww' : (w.comap (σ.symm : F →+* F)).comap (σ : F →+* F) = w := by
    rw [ValuationSubring.comap_comap, RingEquiv.symm_comp]
    rfl
  -- `σ` and its inverse preserve the local ring
  have hpres (ρ : F ≃+* F) (w₁ w₂ : ValuationSubring F) (hw : w₁ = w₂.comap (ρ : F →+* F))
      (h1 : ∀ s, w₁.valuation (j s) < 1 ↔ s ∈ p.asIdeal) (h1' : ∀ s, j s ∈ w₂)
      (h2 : ∀ s, w₂.valuation (j s) < 1 ↔ s ∈ p.asIdeal)
      (h3 : ∀ x : S, ∃ a s, s ∉ p.asIdeal ∧ ρ (j x) * j s = j a) (a : A) :
      ∃ b : A, algebraMap A F b = ρ (algebraMap A F a) := by
    obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl a
    obtain ⟨a₁, s₁, hs₁, h₁⟩ := h3 c
    obtain ⟨a₂, s₂, hs₂, h₂⟩ := h3 s
    have ha₂ : a₂ ∉ p.asIdeal := by
      have h4 : w₂.valuation (j s₂) = 1 := ((w₂.valuation_le_one_iff _).mpr (h1' s₂)).antisymm
        (not_lt.mp ((h2 s₂).not.mpr hs₂))
      rw [← h2, ← h₂, map_mul, h4, mul_one, ← NodeMiddle.valuation_comap_lt_one_iff, ← hw, h1]
      exact s.2
    have hne0 {s : S} (hs : s ∉ p.asIdeal) : j s ≠ 0 := (hu ⟨s, hs⟩).ne_zero
    let d : p.asIdeal.primeCompl := ⟨s₁ * a₂, p.2.mul_notMem hs₁ ha₂⟩
    have hmk (x : S) (t : p.asIdeal.primeCompl) :
        algebraMap A F (IsLocalization.mk' A x t) = j x / j t := by
      rw [eq_div_iff (hu t).ne_zero, ← hA, ← hA, ← map_mul, IsLocalization.mk'_spec]
    refine ⟨IsLocalization.mk' A (a₁ * s₂) d, ?_⟩
    rw [hmk, hmk, map_div₀]
    have h5 : ρ (j c) = j a₁ / j s₁ := by rw [eq_div_iff (hne0 hs₁), h₁]
    have h6 : ρ (j s) = j a₂ / j s₂ := by rw [eq_div_iff (hne0 hs₂), h₂]
    rw [h5, h6]
    have h7 := hne0 hs₁
    have h8 := hne0 hs₂
    have h9 := hne0 ha₂
    change j (a₁ * s₂) / j (s₁ * a₂) = _
    rw [map_mul, map_mul]
    field_simp
  have hτ' (a : K) : σ.symm (algebraMap K F a) = algebraMap K F (τ.symm a) := by
    rw [RingEquiv.symm_apply_eq, hτ, τ.apply_symm_apply]
  have hO' (a : K) : τ.symm a ∈ O ↔ a ∈ O := by rw [← hO, τ.apply_symm_apply]
  have k1 := hpres σ.symm (w.comap (σ.symm : F →+* F)) w rfl hpw' hSw hpw
    (𝒳.exists_mul_eq_of_automorphism η hη σ τ hτ hO hcomp h h hyp hyp hypO hypO
      (w := w.comap (σ.symm : F →+* F)) (by rwa [hww']) (by rwa [hww']) hSw' hpw')
  have k2 := hpres σ w (w.comap (σ.symm : F →+* F)) hww'.symm hpw hSw' hpw'
    (𝒳.exists_mul_eq_of_automorphism η hη σ.symm τ.symm hτ' hO' hcomp' h h hyp hyp hypO hypO
      (w := w) hSw' hpw' hSw hpw)
  choose g hg using k1
  choose f hf using k2
  let s : A ≃+* A :=
    { toFun := f
      invFun := g
      left_inv := fun a => hAinj (by rw [hg, hf, σ.symm_apply_apply])
      right_inv := fun a => hAinj (by rw [hf, hg, σ.apply_symm_apply])
      map_mul' := fun a b => hAinj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_add' := fun a b => hAinj (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  refine hinv σ s (fun a => (hf a).symm) ?_
  have hc {P Q : Ideal A} {v v' : ValuationSubring F}
      (hP : ∀ a, a ∈ P ↔ v.valuation (algebraMap A F a) < 1)
      (hQ : ∀ a, a ∈ Q ↔ v'.valuation (algebraMap A F a) < 1)
      (hvv : v.comap (σ : F →+* F) = v') : P.comap s = Q := by
    ext a
    change f a ∈ P ↔ _
    rw [hP, hf, hQ, ← hvv, NodeMiddle.valuation_comap_lt_one_iff]
  have hinj {a b : ValuationSubring F} (hab : a.comap (σ : F →+* F) = b.comap (σ : F →+* F)) :
      a = b := by
    have h := congrArg (fun u : ValuationSubring F => u.comap (σ.symm : F →+* F)) hab
    rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap, RingEquiv.comp_symm] at h
    exact h
  rcases hσ v (.inl rfl) with h1 | h1 <;> rcases hσ v' (.inr rfl) with h2 | h2
  · exact absurd (hinj (h1.trans h2.symm)) hne
  · exact .inl ⟨hc hPv hPv h1, hc hQv hQv h2⟩
  · exact .inr ⟨hc hPv hQv h1, hc hQv hPv h2⟩
  · exact absurd (hinj (h1.trans h2.symm)) hne

end SectionConjecture.SmoothProjCurve.NormalModel
