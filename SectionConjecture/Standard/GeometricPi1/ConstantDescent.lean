import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import SectionConjecture.Standard.GeometricPi1.ConstantField
import SectionConjecture.Standard.PuncturedLineBaseChange

/-!
# Descent of unramified quotients to countable constants

Let `L/K` be a curve function field over an algebraically closed field of characteristic zero,
and `N/L` a finite Galois extension with group `Q` in which no nontrivial automorphism fixes a
place. All of this is defined over a countable algebraically closed subfield of `K`
(`IsUnramifiedQuotient.exists_countable_model`). The condition on the places is an algebraic
identity: for `g ≠ 1` the elements `g b - b`, for `b` in the integral closure `A_t` of `K[t]` in
`N`, generate the unit ideal of `A_t` (`exists_certificate`).
-/

open WeilCurves.FunctionField
open scoped IntermediateField Pointwise

noncomputable section

namespace SectionConjecture.Standard.GeometricPi1

/-- An automorphism fixing `t` preserves the integral closure of `K[t]`. -/
theorem map_mem_chartRing {K N : Type} [Field K] [Field N] [Algebra K N] {t : N}
    (e : N ≃ₐ[K] N) (het : e t = t) {x : N} (hx : x ∈ chartRing K t) : e x ∈ chartRing K t := by
  let R := Algebra.adjoin K {t}
  have hfix : ∀ r ∈ R, e r = r := by
    intro r hr
    have : R ≤ AlgHom.equalizer (e : N →ₐ[K] N) (AlgHom.id K N) :=
      Algebra.adjoin_le (by simpa using het)
    exact this hr
  have hx' : IsIntegral R x := hx
  let e' : N →ₐ[R] N := { (e : N →+* N) with commutes' := fun r ↦ hfix r r.2 }
  exact hx'.map e'

section Certificate

variable {K N : Type} [Field K] [Field N] [Algebra K N] [PerfectField K] [IsFunctionField K N]

/-- If `g ≠ 1` fixes `t` but no place of `N/K` containing `t`, then the elements `g b - b` with
`b` integral over `K[t]` generate the unit ideal. -/
theorem exists_certificate {t : N} (ht : Transcendental K t) (g : N ≃ₐ[K] N) (hgt : g t = t)
    (hg : g ≠ 1) (h : ∀ P : WeilCurves.FunctionField.Place K N, t ∈ P.1 →
      ¬ ∀ x, g x ∈ P.1 ↔ x ∈ P.1) :
    ∃ (n : ℕ) (x b : Fin n → N), (∀ i, x i ∈ chartRing K t) ∧ (∀ i, b i ∈ chartRing K t) ∧
      ∑ i, x i * (g (b i) - b i) = 1 := by
  have : Fact (Transcendental K t) := ⟨ht⟩
  let A := chartRing K t
  let γ (b : A) : A := ⟨g b, map_mem_chartRing g hgt b.2⟩
  let I : Ideal A := Ideal.span (Set.range fun b ↦ γ b - b)
  have hI : I = ⊤ := by
    by_contra hI
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    have hγ (b : A) : γ b - b ∈ M := hIM (Ideal.subset_span ⟨b, rfl⟩)
    have hM0 : M ≠ ⊥ := by
      rintro rfl
      refine hg (AlgEquiv.ext fun x ↦ ?_)
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      have h1 (b : A) : g (algebraMap A N b) = algebraMap A N b :=
        congrArg (algebraMap A N) (sub_eq_zero.mp (Ideal.mem_bot.mp (hγ b)))
      rw [map_div₀, h1, h1]; rfl
    let v : IsDedekindDomain.HeightOneSpectrum A := ⟨M, hM.isPrime, hM0⟩
    let P := Place.ofChart t v
    have hP : t ∈ P.1 := Place.self_mem_ofChart t v
    let P' : WeilCurves.FunctionField.Place K N := ⟨P.1.comap (g : N →+* N), fun htop ↦ by
        refine P.ne_top (top_unique fun x _ ↦ ?_)
        have : g.symm x ∈ P.1.comap (g : N →+* N) := by
          rw [htop]; exact ValuationSubring.mem_top _
        have h2 : g (g.symm x) ∈ P.1 := this
        rwa [AlgEquiv.apply_symm_apply] at h2, fun c ↦ by
        change g (algebraMap K N c) ∈ P.1
        rw [g.commutes]; exact P.algebraMap_mem c⟩
    have hP't : t ∈ P'.1 := by
      change g t ∈ P.1
      rwa [hgt]
    have hP'v : P'.toChart t hP't = v := by
      ext r
      have h1 : r ∈ v.asIdeal ↔ (γ r) ∈ v.asIdeal := by
        have := hγ r
        exact ⟨fun h ↦ by simpa using M.add_mem this h, fun h ↦ by simpa using M.sub_mem h this⟩
      rw [Place.mem_toChart_iff, h1, ← Place.toChart_ofChart t v, Place.mem_toChart_iff]
      rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
      change _ ↔ g r = 0 ∨ (g r)⁻¹ ∉ P.1
      rw [map_eq_zero_iff g g.injective, ← map_inv₀]
      rfl
    have hPP : P' = P := by
      rw [← Place.ofChart_toChart t P' hP't, hP'v]
    refine h P hP fun x ↦ ?_
    change x ∈ P'.1 ↔ _
    rw [hPP]
  have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨n, f, b, hfb⟩ := Submodule.mem_span_set'.mp h1
  choose c hc using fun i ↦ (b i).2
  refine ⟨n, fun i ↦ f i, fun i ↦ c i, fun i ↦ (f i).2, fun i ↦ (c i).2, ?_⟩
  have h2 := congrArg (algebraMap A N) hfb
  rw [map_sum, map_one] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hc i, smul_eq_mul, map_mul]
  rfl

end Certificate

/-- An element integral over `K[t]` is integral over `k₀[t]` as soon as the subfield `k₀` of `K`
contains finitely many given constants. -/
theorem exists_finite_constants {K N : Type} [Field K] [Field N] [Algebra K N] {t x : N}
    (hx : x ∈ chartRing K t) :
    ∃ C : Set K, C.Finite ∧ ∀ k₀ : Subfield K, C ⊆ k₀ → x ∈ chartRing k₀ t := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  have hc (a : Algebra.adjoin K {t}) : ∃ C : Set K, C.Finite ∧
      ∀ k₀ : Subfield K, C ⊆ k₀ → (a : N) ∈ Algebra.adjoin k₀ {t} := by
    obtain ⟨a, ha⟩ := a
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, rfl⟩ := ha
    refine ⟨q.coeffs, Finset.finite_toSet _, fun k₀ hk ↦ ?_⟩
    change Polynomial.aeval t q ∈ _
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun i _ ↦ ?_
    by_cases h0 : q.coeff i = 0
    · rw [h0, zero_smul]; exact zero_mem _
    have h1 : q.coeff i ∈ k₀ := hk (Polynomial.coeff_mem_coeffs h0)
    exact Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton _ _) i)
      (⟨_, h1⟩ : k₀)
  choose C hCf hC using hc
  refine ⟨⋃ i ∈ p.support, C (p.coeff i), p.support.finite_toSet.biUnion fun _ _ ↦ hCf _,
    fun k₀ hk ↦ ?_⟩
  let R := Algebra.adjoin k₀ {t}
  let q := p.map (algebraMap (Algebra.adjoin K {t}) N)
  have hq : q ∈ Polynomial.lifts (algebraMap R N) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map]
    by_cases h0 : p.coeff i = 0
    · exact ⟨0, by rw [h0, map_zero, map_zero]⟩
    · exact ⟨⟨_, hC (p.coeff i) k₀ ((Set.subset_biUnion_of_mem (u := fun i ↦ C (p.coeff i))
        (Polynomial.mem_support_iff.mpr h0)).trans hk)⟩, rfl⟩
  obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hq (hp.map _)
  refine ⟨r, hrm, ?_⟩
  rw [← Polynomial.eval_map, hr, Polynomial.eval_map]
  exact hpx

/-- A subextension `E ∋ t` of a function field `N/k`, with `t` transcendental, is a function
field. -/
theorem isFunctionField_of_tower {k E N : Type} [Field k] [Field E] [Field N] [Algebra k E]
    [Algebra k N] [Algebra E N] [IsScalarTower k E N] [IsFunctionField k N] {t : E}
    (ht : Transcendental k t) : IsFunctionField k E := by
  have h1 : Algebra.trdeg k k⟮t⟯ + Algebra.trdeg k⟮t⟯ N = 1 := by
    rw [trdeg_add_eq k k⟮t⟯ (A := N), trdeg_eq_one k N]
  have h2 : Algebra.trdeg k k⟮t⟯ ≠ 0 := by
    intro h
    have := (trdeg_eq_zero_iff (R := k) (A := k⟮t⟯)).mp h
    have h3 : IsAlgebraic k (IntermediateField.AdjoinSimple.gen k t) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact ht (h3.algebraMap (A := E))
  have h3 : Algebra.trdeg k⟮t⟯ N = 0 := by
    have h4 : Algebra.trdeg k k⟮t⟯ = 1 :=
      le_antisymm (h1 ▸ self_le_add_right _ _) (Cardinal.one_le_iff_ne_zero.mpr h2)
    rw [h4] at h1
    exact Cardinal.eq_of_add_eq_add_left (a := 1) (by rw [h1, add_zero]) Cardinal.one_lt_aleph0
  have h5 : Algebra.IsAlgebraic k⟮t⟯ N := (trdeg_eq_zero_iff).mp h3
  obtain ⟨S, hS⟩ := exists_finset_adjoin_eq_top k N
  have : Algebra.EssFiniteType k N := IntermediateField.fg_top_iff.mp ⟨S, hS⟩
  have : Algebra.EssFiniteType k⟮t⟯ N := .of_comp k k⟮t⟯ N
  have h6 : FiniteDimensional k⟮t⟯ N := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact ⟨t, ht, FiniteDimensional.of_injective (IsScalarTower.toAlgHom k⟮t⟯ E N).toLinearMap
    (algebraMap E N).injective⟩

/-- A function field over an algebraically closed field is a curve function field. -/
theorem isCurveFunctionField_of_isFunctionField {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    [Algebra k E] [IsFunctionField k E] : IsCurveFunctionField k E := by
  obtain ⟨S, hS⟩ := exists_finset_adjoin_eq_top k E
  refine ⟨⟨S, hS⟩, trdeg_eq_one k E, fun x hx ↦ ?_⟩
  have := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮x⟯
  exact IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_adjoin_simple_self k x)

/-- A field generated over `k` by finitely many elements algebraic over `k(t)`, one of which is
the transcendental element `t`, is a function field. -/
theorem isFunctionField_adjoin_of_isAlgebraic {k N : Type} [Field k] [Field N] [Algebra k N]
    {t : N} (ht : Transcendental k t) {S : Set N} (hS : S.Finite) (htS : t ∈ S)
    (halg : ∀ s ∈ S, IsAlgebraic k⟮t⟯ s) : IsFunctionField k (IntermediateField.adjoin k S) := by
  set E := IntermediateField.adjoin k S with hE
  have hle : k⟮t⟯ ≤ E := IntermediateField.adjoin.mono k _ _ (Set.singleton_subset_iff.mpr htS)
  let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k⟮t⟯ E N := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k⟮t⟯ E := .of_algebraMap_eq fun _ ↦ rfl
  have halgE : E ≤ (algebraicClosure k⟮t⟯ N).restrictScalars k :=
    IntermediateField.adjoin_le_iff.mpr fun s hs ↦ mem_algebraicClosure_iff.mpr (halg s hs)
  have : Algebra.IsAlgebraic k⟮t⟯ E := ⟨fun x ↦
    (isAlgebraic_algebraMap_iff (algebraMap E N).injective).mp
      (mem_algebraicClosure_iff.mp (halgE x.2))⟩
  have : Algebra.EssFiniteType k E := by
    rw [IntermediateField.essFiniteType_iff]
    exact IntermediateField.fg_adjoin_of_finite hS
  have : Algebra.EssFiniteType k⟮t⟯ E := .of_comp k k⟮t⟯ E
  have : FiniteDimensional k⟮t⟯ E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let τ : E := ⟨t, IntermediateField.subset_adjoin k S htS⟩
  have hτ : Transcendental k τ := fun h ↦ ht (h.algebraMap (A := N))
  let g : k⟮t⟯ →+* k⟮τ⟯ := (algebraMap k⟮t⟯ E).codRestrict _ fun x ↦ by
    have h1 : k⟮t⟯ ≤ k⟮τ⟯.map E.val := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨τ, IntermediateField.mem_adjoin_simple_self k τ, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1 x.2
    have h2 : algebraMap k⟮t⟯ E x = y := Subtype.ext hyx.symm
    rw [h2]; exact hy
  let := g.toAlgebra
  have : IsScalarTower k⟮t⟯ k⟮τ⟯ E := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨τ, hτ, FiniteDimensional.right k⟮t⟯ k⟮τ⟯ E⟩

section Descend

variable {k K L N : Type} [Field k] [Field K] [Field L] [Field N] [Algebra k L]
  [Algebra k N] [Algebra K L] [Algebra K N] [Algebra L N] 
  [IsScalarTower k L N] [IsScalarTower K L N]

/-- **Descent.** Let `N/L` be finite Galois, and let `S ∋ t` be a finite Galois-stable set of
elements of `N` that generates `N` over `K`, consists of elements integral over `k[t]` or
`k[t⁻¹]`, and contains the certificates of `exists_certificate` for `t` and `t⁻¹`. Then
`L₀ = L ∩ k(S)` is a curve function field over `k` with `K L₀ = L`, and `Gal(N/L)` is an
unramified quotient over `L₀`. -/
theorem descend [IsAlgClosed k] [CharZero k] [FiniteDimensional L N] [IsGalois L N] {t : L}
    (ht : Transcendental k t) {S : Set N} (hS : S.Finite) (htS : algebraMap L N t ∈ S)
    (hint : ∀ s ∈ S, s ∈ chartRing k (algebraMap L N t) ∨ s ∈ chartRing k (algebraMap L N t)⁻¹)
    (hstab : ∀ g : Gal(N/L), ∀ s ∈ S, g s ∈ S) (hgen : IntermediateField.adjoin K S = ⊤)
    (hcert : ∀ g : Gal(N/L), g ≠ 1 →
      ∀ u : N, u = algebraMap L N t ∨ u = (algebraMap L N t)⁻¹ →
      ∃ (n : ℕ) (x b : Fin n → N), (∀ i, x i ∈ S ∧ x i ∈ chartRing k u) ∧
        (∀ i, b i ∈ S ∧ b i ∈ chartRing k u) ∧ ∑ i, x i * (g (b i) - b i) = 1) :
    ∃ L₀ : IntermediateField k L, IsCurveFunctionField k L₀ ∧
      IntermediateField.adjoin K (Set.range (algebraMap L₀ L)) = ⊤ ∧
      IsUnramifiedQuotient k L₀ Gal(N/L) := by
  let N₀ := IntermediateField.adjoin k S
  let L₀ : IntermediateField k L := N₀.comap (IsScalarTower.toAlgHom k L N)
  have hL₀ (x : L) : x ∈ L₀ ↔ algebraMap L N x ∈ N₀ := Iff.rfl
  let τ := algebraMap L N t
  have hτ : Transcendental k τ := fun h ↦
    ht ((isAlgebraic_algebraMap_iff (algebraMap L N).injective).mp h)
  have hτN : τ ∈ N₀ := IntermediateField.subset_adjoin k S htS
  have halg : ∀ s ∈ S, IsAlgebraic k⟮τ⟯ s := by
    have key (u : N) (hu : u ∈ k⟮τ⟯) (s : N) (hs : s ∈ chartRing k u) : IsAlgebraic k⟮τ⟯ s := by
      have h1 : Algebra.adjoin k {u} ≤ k⟮τ⟯.toSubalgebra :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr hu)
      let f : Algebra.adjoin k {u} →+* k⟮τ⟯ := Subalgebra.inclusion h1
      have h2 : IsIntegral (Algebra.adjoin k {u}) s := hs
      exact (h2.map_of_comp_eq f (RingHom.id N) rfl).isAlgebraic
    intro s hs
    have h0 := IntermediateField.mem_adjoin_simple_self k τ
    exact (hint s hs).elim (key _ h0 s) (key _ (inv_mem h0) s)
  have hFN : IsFunctionField k N₀ := isFunctionField_adjoin_of_isAlgebraic hτ hS htS halg
  let : Algebra L₀ N₀ := RingHom.toAlgebra
    (((algebraMap L N).comp (algebraMap L₀ L)).codRestrict N₀.toSubalgebra.toSubring
      fun x ↦ x.2)
  have hLN (x : L₀) : ((algebraMap L₀ N₀ x : N₀) : N) = algebraMap L N x := rfl
  have : IsScalarTower k L₀ N₀ := .of_algebraMap_eq fun c ↦ Subtype.ext
    (IsScalarTower.algebraMap_apply k L N c)
  let t₀ : L₀ := ⟨t, hτN⟩
  have ht₀ : Transcendental k t₀ := fun h ↦ ht (h.algebraMap (A := L))
  have hFL : IsFunctionField k L₀ := isFunctionField_of_tower (N := N₀) ht₀
  have hG (g : Gal(N/L)) (x : N) (hx : x ∈ N₀) : g x ∈ N₀ := by
    have : N₀ ≤ N₀.comap (g.restrictScalars k : N →ₐ[k] N) :=
      IntermediateField.adjoin_le_iff.mpr fun s hs ↦
        IntermediateField.subset_adjoin k S (hstab g s hs)
    exact this hx
  let : MulSemiringAction Gal(N/L) N₀ :=
    { smul := fun g x ↦ ⟨g x, hG g x x.2⟩
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun g ↦ Subtype.ext (map_zero g)
      smul_add := fun g _ _ ↦ Subtype.ext (map_add g _ _)
      smul_one := fun g ↦ Subtype.ext (map_one g)
      smul_mul := fun g _ _ ↦ Subtype.ext (map_mul g _ _) }
  have hsmul (g : Gal(N/L)) (x : N₀) : ((g • x : N₀) : N) = g x := rfl
  have : IsGaloisGroup Gal(N/L) L₀ N₀ :=
    { faithful := ⟨fun {g g'} h ↦ AlgEquiv.ext fun x ↦ by
        have hx : x ∈ IntermediateField.adjoin K S := hgen ▸ IntermediateField.mem_top
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx => exact congrArg Subtype.val (h ⟨x, IntermediateField.subset_adjoin k S hx⟩)
        | algebraMap c =>
          rw [IsScalarTower.algebraMap_apply K L N, g.commutes, g'.commutes]
        | add x y _ _ h h' => rw [map_add, map_add, h, h']
        | inv x _ h => rw [map_inv₀, map_inv₀, h]
        | mul x y _ _ h h' => rw [map_mul, map_mul, h, h']⟩
      commutes := ⟨fun g a x ↦ Subtype.ext <| by
        rw [hsmul, Algebra.smul_def, Algebra.smul_def]
        change g (algebraMap L N a * x) = algebraMap L N a * g x
        rw [map_mul, g.commutes]⟩
      isInvariant := ⟨fun x hx ↦ by
        have h1 : (x : N) ∈ (⊥ : IntermediateField L N) := by
          rw [IsGalois.mem_bot_iff_fixed]
          exact fun g ↦ congrArg Subtype.val (hx g)
        obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp h1
        exact ⟨⟨y, (hL₀ y).mpr (hy ▸ x.2)⟩, Subtype.ext hy⟩⟩ }
  have hfin : FiniteDimensional L₀ N₀ := IsGaloisGroup.finiteDimensional Gal(N/L) L₀ N₀
  have hgal : IsGalois L₀ N₀ := IsGaloisGroup.isGalois Gal(N/L) L₀ N₀
  let e : Gal(N/L) ≃* Gal(N₀/L₀) := IsGaloisGroup.mulEquivAlgEquiv Gal(N/L) L₀ N₀
  have he (g : Gal(N/L)) (x : N₀) : ((e g x : N₀) : N) = g x := rfl
  refine ⟨L₀, isCurveFunctionField_of_isFunctionField, ?_,
    N₀, inferInstance, inferInstance, hfin, hgal, ⟨e.symm⟩, fun V hV hVk g' hg' ↦ ?_⟩
  · set E := IntermediateField.adjoin K (Set.range (algebraMap L₀ L)) with hE
    have hLE (a : L₀) : (a : L) ∈ E := IntermediateField.subset_adjoin K _ ⟨a, rfl⟩
    -- `N` is spanned by `N₀` over `E = K L₀`.
    have hspan : Submodule.span E (N₀ : Set N) = ⊤ := by
      have h1 : IntermediateField.adjoin E (N₀ : Set N) = ⊤ := by
        have hle : IntermediateField.adjoin K S ≤
            (IntermediateField.adjoin E (N₀ : Set N)).restrictScalars K :=
          IntermediateField.adjoin_le_iff.mpr fun s hs ↦
            IntermediateField.subset_adjoin E _ (IntermediateField.subset_adjoin k S hs)
        exact eq_top_iff.mpr fun x _ ↦ hle (hgen ▸ IntermediateField.mem_top)
      have h2 : ∀ x ∈ (N₀ : Set N), IsAlgebraic E x := fun x hx ↦ by
        let f : L₀ →+* E := (algebraMap L₀ L).codRestrict E hLE
        exact (Algebra.IsAlgebraic.isAlgebraic (R := L₀) (⟨x, hx⟩ : N₀)).ringHom_of_comp_eq
          f (algebraMap N₀ N) f.injective rfl
      have h3 : Algebra.adjoin E (N₀ : Set N) = ⊤ := by
        rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic h2, h1]
        rfl
      have h4 := Algebra.adjoin_eq_span E (N₀ : Set N)
      rw [h3, show (N₀ : Set N) = (N₀.toSubalgebra.toSubmonoid : Set N) from rfl,
        Submonoid.closure_eq] at h4
      exact h4.symm
    -- The trace of an element of `N₀` lies in `L₀`, so the traces of all elements lie in `E`.
    have htr (x : N) : ∃ y ∈ E, algebraMap L N y = ∑ g : Gal(N/L), g x := by
      have hx : x ∈ Submodule.span E (N₀ : Set N) := hspan ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := L₀) (G := Gal(N/L))
          (∑ g : Gal(N/L), g • (⟨x, hx⟩ : N₀)) fun h ↦ by
            rw [Finset.smul_sum]
            simp_rw [← mul_smul]
            exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl
        refine ⟨a, hLE a, ?_⟩
        have := congrArg (algebraMap N₀ N) ha
        rw [map_sum] at this
        exact this
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add x y _ _ h h' =>
        obtain ⟨a, ha, ha'⟩ := h
        obtain ⟨b, hb, hb'⟩ := h'
        exact ⟨a + b, add_mem ha hb, by simp [ha', hb', Finset.sum_add_distrib]⟩
      | smul c x _ h =>
        obtain ⟨a, ha, ha'⟩ := h
        refine ⟨c * a, mul_mem c.2 ha, ?_⟩
        rw [map_mul, ha', Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Algebra.smul_def, map_mul]
        congr 1
        exact (g.commutes _).symm
    refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨z, hz, hzy⟩ := htr (algebraMap L N y)
    simp only [AlgEquiv.commutes, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hzy
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    have hc : (Fintype.card Gal(N/L) : L) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h1 : z = Fintype.card Gal(N/L) * y := (algebraMap L N).injective (by
      rw [hzy, map_mul, map_natCast])
    have h2 : y = (Fintype.card Gal(N/L) : L)⁻¹ * z := by rw [h1, inv_mul_cancel_left₀ hc]
    rw [h2]
    exact mul_mem (inv_mem (natCast_mem _ _)) hz
  · obtain ⟨g, rfl⟩ := e.surjective g'
    by_contra hne
    have hg1 : g ≠ 1 := fun h ↦ hne (by rw [h, map_one])
    have hgk (g : Gal(N/L)) (c : k) : e g (algebraMap k N₀ c) = algebraMap k N₀ c := by
      rw [IsScalarTower.algebraMap_apply k L₀ N₀, AlgEquiv.commutes]
    have hVk (c : k) : algebraMap k N₀ c ∈ V := by
      rw [IsScalarTower.algebraMap_apply k L₀ N₀]; exact hVk c
    -- `g b - b` is a nonunit of `V` for all `b ∈ V`.
    have hres (b : N₀) (hb : b ∈ V) : e g b - b ∈ V.nonunits := by
      let P : WeilCurves.FunctionField.Place k N₀ := ⟨V, hV, hVk⟩
      obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_nonunits P hb
      have hgnon (y : N₀) (hy : y ∈ V.nonunits) : e g y ∈ V.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff_or] at hy ⊢
        refine hy.imp (fun h ↦ by rw [h, map_zero]) fun h h' ↦ h ?_
        have h2 : (e g)⁻¹ • V = V := inv_smul_eq_iff.mpr hg'.symm
        have h3 : (e g)⁻¹ (e g y)⁻¹ ∈ V := by
          rw [← h2]; exact ValuationSubring.smul_mem_pointwise_smul (e g)⁻¹ _ V h'
        rw [← map_inv₀] at h3
        rwa [← AlgEquiv.mul_apply, inv_mul_cancel] at h3
      have h1 := hgnon _ hc
      rw [map_sub, hgk] at h1
      have h2 := sub_mem h1 hc
      rwa [sub_sub_sub_cancel_right] at h2
    obtain ⟨W, hW⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap N₀ N) V
    have hWV (x : N₀) : (x : N) ∈ W ↔ x ∈ V := by rw [← hW]; rfl
    obtain ⟨u, hu, huW⟩ : ∃ u : N, (u = algebraMap L N t ∨ u = (algebraMap L N t)⁻¹) ∧ u ∈ W :=
      (W.mem_or_inv_mem τ).elim (fun h ↦ ⟨_, .inl rfl, h⟩) fun h ↦ ⟨_, .inr rfl, h⟩
    obtain ⟨n, x, b, hx, hb, h1⟩ := hcert g hg1 u hu
    have hchart (y : N) (hy : y ∈ chartRing k u) : y ∈ W :=
      mem_of_mem_chartRing W (fun c ↦ (hWV (algebraMap k N₀ c)).mpr (hVk c)) huW hy
    have hSN (y : N) (hy : y ∈ S) : y ∈ N₀ := IntermediateField.subset_adjoin k S hy
    have h2 : (∑ i, (⟨x i, hSN _ (hx i).1⟩ : N₀) *
        (e g ⟨b i, hSN _ (hb i).1⟩ - ⟨b i, hSN _ (hb i).1⟩)) = 1 := by
      apply (algebraMap N₀ N).injective
      rw [map_sum, map_one, ← h1]
      rfl
    have h3 : (1 : N₀) ∈ V.nonunits := by
      rw [← h2]
      refine sum_mem fun i _ ↦ ?_
      have h4 : x i ∈ W := hchart _ (hx i).2
      have h5 := hres ⟨b i, hSN _ (hb i).1⟩ ((hWV _).mp (hchart _ (hb i).2))
      have h6 : (⟨x i, hSN _ (hx i).1⟩ : N₀) ∈ V := (hWV _).mp h4
      rw [ValuationSubring.mem_nonunits_iff] at h5 ⊢
      rw [map_mul]
      calc _ < (1 : V.ValueGroup) * 1 := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
            ((V.valuation_le_one_iff _).mpr h6) h5 zero_le zero_lt_one
        _ = 1 := one_mul 1
    rw [ValuationSubring.mem_nonunits_iff_or] at h3
    exact h3.elim one_ne_zero fun h ↦ h (by rw [inv_one]; exact V.one_mem)

end Descend

/-- **Countable models.** An unramified quotient over a curve function field `L/K`, with `K`
algebraically closed of characteristic zero, is one over some `L₀/k` with `k` a countable
algebraically closed subfield of `K` and `L = K L₀`. -/
theorem IsUnramifiedQuotient.exists_countable_model {K L Q : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field L] [Algebra K L] [Group Q] (hL : IsCurveFunctionField K L)
    (h : IsUnramifiedQuotient K L Q) :
    ∃ (k : Subfield K) (L₀ : IntermediateField k L), Countable k ∧ IsAlgClosed k ∧
      IsCurveFunctionField k L₀ ∧ IntermediateField.adjoin K (Set.range (algebraMap L₀ L)) = ⊤ ∧
      IsUnramifiedQuotient k L₀ Q := by
  classical
  obtain ⟨N, _, _, _, _, ⟨q⟩, hN⟩ := h
  let := Algebra.compHom N (algebraMap K L)
  have : IsScalarTower K L N := .of_algebraMap_eq fun _ ↦ rfl
  have hNc : IsCurveFunctionField K N := curve_of_finite_extension_of_isAlgClosed (E := L) hL
  have hNF : IsFunctionField K N := hNc.isFunctionField
  have hLF : IsFunctionField K L := hL.isFunctionField
  obtain ⟨t, ht⟩ := WeilCurves.FunctionField.exists_transcendental K L
  let τ := algebraMap L N t
  have hτ : Transcendental K τ := fun h ↦
    ht ((isAlgebraic_algebraMap_iff (algebraMap L N).injective).mp h)
  have hτi : Transcendental K τ⁻¹ := transcendental_inv hτ
  have hgτ (g : Gal(N/L)) (u : N) (hu : u = τ ∨ u = τ⁻¹) : g u = u := by
    rcases hu with rfl | rfl
    · exact g.commutes t
    · rw [map_inv₀, g.commutes t]
  have hcert (g : Gal(N/L)) (u : N) (hu : u = τ ∨ u = τ⁻¹) (hg : g ≠ 1) :
      ∃ (n : ℕ) (x b : Fin n → N), (∀ i, x i ∈ chartRing K u) ∧ (∀ i, b i ∈ chartRing K u) ∧
        ∑ i, x i * (g (b i) - b i) = 1 := by
    refine exists_certificate (t := u) (by rcases hu with rfl | rfl <;> assumption)
      (g.restrictScalars K) (hgτ g u hu) (fun h ↦ hg (AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x))
      fun P _ hP ↦ hg (hN P.1 P.ne_top P.algebraMap_mem g ?_)
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hP]
    change g (g⁻¹ x) ∈ P.1 ↔ _
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  choose! n x b hx hb hsum using hcert
  -- Generators of `N`, integral over `K[t]`.
  obtain ⟨S₀, hS₀⟩ := exists_finset_adjoin_eq_top K N
  have : Fact (Transcendental K τ) := ⟨hτ⟩
  have hfrac (s : N) : ∃ a b : N, a ∈ chartRing K τ ∧ b ∈ chartRing K τ ∧ s = a / b := by
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := chartRing K τ) s
    exact ⟨a, b, a.2, b.2, h.symm⟩
  choose num den hnum hden hnd using hfrac
  let T : Set N := {τ} ∪ num '' S₀ ∪ den '' S₀ ∪
    ⋃ g : Gal(N/L), ⋃ u ∈ ({τ, τ⁻¹} : Set N), if g = 1 then ∅ else
      Set.range (x g u) ∪ Set.range (b g u)
  have hTf : T.Finite := by
    refine (((Set.finite_singleton _).union (S₀.finite_toSet.image _)).union
      (S₀.finite_toSet.image _)).union (Set.finite_iUnion fun g ↦
        ((Set.finite_singleton _).insert _).biUnion fun u _ ↦ ?_)
    split_ifs
    · exact Set.finite_empty
    · exact (Set.finite_range _).union (Set.finite_range _)
  have hTc : ∀ s ∈ T, s ∈ chartRing K τ ∨ s ∈ chartRing K τ⁻¹ := by
    rintro s (((rfl | ⟨a, -, rfl⟩) | ⟨a, -, rfl⟩) | hs)
    · exact .inl (self_mem_chartRing K τ)
    · exact .inl (hnum a)
    · exact .inl (hden a)
    · simp only [Set.mem_iUnion] at hs
      obtain ⟨g, u, hu, hs⟩ := hs
      split_ifs at hs with hg
      · exact hs.elim
      have : s ∈ chartRing K u := by
        rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hx g u hu hg i
        · exact hb g u hu hg i
      rcases hu with rfl | rfl
      · exact .inl this
      · exact .inr this
  let S : Set N := ⋃ g : Gal(N/L), g '' T
  have hSf : S.Finite := Set.finite_iUnion fun g ↦ hTf.image _
  have hTS : T ⊆ S := fun s hs ↦ Set.mem_iUnion.mpr ⟨1, s, hs, rfl⟩
  have hSc : ∀ s ∈ S, s ∈ chartRing K τ ∨ s ∈ chartRing K τ⁻¹ := by
    intro s hs
    obtain ⟨g, s', hs', rfl⟩ := Set.mem_iUnion.mp hs
    exact (hTc s' hs').imp (map_mem_chartRing (g.restrictScalars K) (hgτ g _ (.inl rfl)))
      (map_mem_chartRing (g.restrictScalars K) (hgτ g _ (.inr rfl)))
  -- The constants.
  have hC (s u : N) : ∃ C : Set K, C.Finite ∧ (s ∈ chartRing K u →
      ∀ k₀ : Subfield K, C ⊆ k₀ → s ∈ chartRing k₀ u) := by
    by_cases h : s ∈ chartRing K u
    · obtain ⟨C, hC, h'⟩ := exists_finite_constants h
      exact ⟨C, hC, fun _ ↦ h'⟩
    · exact ⟨∅, Set.finite_empty, fun h' ↦ (h h').elim⟩
  choose C hCf hC using hC
  obtain ⟨k, hk, hkc, hCk⟩ := exists_countable_isAlgClosed_subfield
    (⋃ s ∈ S, C s τ ∪ C s τ⁻¹) (hSf.biUnion fun s _ ↦ (hCf _ _).union (hCf _ _))
  have hkS (s : N) (hs : s ∈ S) (u : N) (hu : u = τ ∨ u = τ⁻¹) (h : s ∈ chartRing K u) :
      s ∈ chartRing k u := by
    have h1 := (Set.subset_biUnion_of_mem (u := fun s ↦ C s τ ∪ C s τ⁻¹) hs).trans hCk
    refine hC s u h k (Set.Subset.trans ?_ h1)
    rcases hu with rfl | rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  have hTu (g : Gal(N/L)) (hg : g ≠ 1) (u : N) (hu : u = τ ∨ u = τ⁻¹) :
      Set.range (x g u) ∪ Set.range (b g u) ⊆ T := by
    refine Set.Subset.trans ?_ Set.subset_union_right
    refine Set.Subset.trans ?_ (Set.subset_iUnion _ g)
    refine Set.Subset.trans ?_ (Set.subset_biUnion_of_mem (show u ∈ ({τ, τ⁻¹} : Set N) from hu))
    rw [ite_eq_right hg]
  have htk : Transcendental k t := fun h ↦ ht (h.tower_top K)
  obtain ⟨L₀, h1, h2, h3⟩ := descend (k := k) (K := K) (L := L) (N := N) htk hSf
    (hTS (.inl (.inl (.inl rfl))))
    (fun s hs ↦ (hSc s hs).imp (hkS s hs _ (.inl rfl)) (hkS s hs _ (.inr rfl)))
    (fun g s hs ↦ by
      obtain ⟨g', s', hs', rfl⟩ := Set.mem_iUnion.mp hs
      exact Set.mem_iUnion.mpr ⟨g * g', s', hs', rfl⟩)
    (by
      rw [eq_top_iff, ← hS₀, IntermediateField.adjoin_le_iff]
      intro s hs
      rw [hnd s]
      exact div_mem
        (IntermediateField.subset_adjoin _ _ (hTS (.inl (.inl (.inr ⟨s, hs, rfl⟩)))))
        (IntermediateField.subset_adjoin _ _ (hTS (.inl (.inr ⟨s, hs, rfl⟩)))))
    (fun g hg u hu ↦ ⟨n g u, x g u, b g u,
      fun i ↦ have h := hTS (hTu g hg u hu (.inl ⟨i, rfl⟩)); ⟨h, hkS _ h u hu (hx g u hu hg i)⟩,
      fun i ↦ have h := hTS (hTu g hg u hu (.inr ⟨i, rfl⟩)); ⟨h, hkS _ h u hu (hb g u hu hg i)⟩,
      hsum g u hu hg⟩)
  obtain ⟨N', _, _, _, _, ⟨q'⟩, hN'⟩ := h3
  exact ⟨k, L₀, hkc, hk, h1, h2, N', _, _, inferInstance, inferInstance, ⟨q'.trans q⟩, hN'⟩

end SectionConjecture.Standard.GeometricPi1
