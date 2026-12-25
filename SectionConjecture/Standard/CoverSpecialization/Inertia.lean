import SectionConjecture.Standard.CoverSpecialization.FieldExtension
import SectionConjecture.Foundations.RankOneValuation
import SectionConjecture.PartI.GaussValuation
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Trivial inertia along the special fibre

Let `W` be a valuation ring of an algebraically closed field `K`, `C` a `W`-algebra and `ξ` a prime
of `C` over the maximal ideal of `W` such that every element of `C_ξ` is an element of `W` times a
unit: `C_ξ` is a valuation ring with the value group of `W`. Let `E` be a finite étale Galois
cover of `C ⊗ K` with group `G`, of order invertible in `W`, and `N` the integral closure of `C`
in `E`.

`exists_mem_span_smul_sub`: `G` acts freely on `N` over a neighbourhood of `ξ`.

This replaces Abhyankar's lemma: since the value group of `K` is divisible, the extension is
unramified at `ξ`. Concretely, let `σ ≠ 1` act trivially modulo a prime `M` of `N` over `ξ`. There
is `z ∈ E` with `∑ₖ σᵏ z = 0`, not vanishing at the generization of `M`. After division by an
element of `K` it is a unit at `M`, and then `∑ₖ σᵏ z ≡ ord(σ) z` is a unit at `M` too, which is
absurd.
-/

namespace SectionConjecture.Standard.CoverSpecialization

open Polynomial

/-- Let `N` be integrally closed in `E` and `u ∈ E` a root of a polynomial over `N` with a
coefficient outside the prime `M`. Then `u` is a fraction `b' / b` with `b, b' ∈ N` not both in
`M`. -/
theorem exists_mul_eq_of_aeval_eq_zero {N E : Type*} [CommRing N] [CommRing E] [Algebra N E]
    (hinj : Function.Injective (algebraMap N E))
    (hN : ∀ z : E, IsIntegral N z → z ∈ (algebraMap N E).range) (M : Ideal N) (u : E)
    (p : N[X]) (hp : ∃ i, p.coeff i ∉ M) (hu : aeval u p = 0) :
    ∃ b b' : N, algebraMap N E b' = algebraMap N E b * u ∧ (b ∉ M ∨ b' ∉ M) := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
  obtain ⟨β, hβ⟩ := hN _ (isIntegral_leadingCoeff_smul p u hu)
  rw [Algebra.smul_def] at hβ
  by_cases hc : p.leadingCoeff ∈ M ∧ β ∈ M
  swap
  · exact ⟨_, β, hβ, not_and_or.mp hc⟩
  obtain ⟨hlc, hβM⟩ := hc
  obtain ⟨i, hi⟩ := hp
  rcases d with _ | d
  · rw [eq_C_of_natDegree_eq_zero h, aeval_C, map_eq_zero_iff _ hinj] at hu
    rw [eq_C_of_natDegree_eq_zero h, hu] at hi
    simp at hi
  let q := p - C p.leadingCoeff * X ^ (d + 1) + C β * X ^ d
  have hcoeff (k : ℕ) : q.coeff k = p.coeff k - (if k = d + 1 then p.leadingCoeff else 0) +
      if k = d then β else 0 := by
    simp only [q, coeff_add, coeff_sub, coeff_C_mul_X_pow]
  refine ih q.natDegree ?_ q ⟨i, ?_⟩ ?_ rfl
  · refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    rw [hcoeff, ite_eq_right (by omega : k ≠ d), add_zero]
    split_ifs with hk'
    · rw [hk', leadingCoeff, h, sub_self]
    · rw [sub_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [hcoeff]
    intro hmem
    refine hi ?_
    have h₁ : (if i = d + 1 then p.leadingCoeff else 0) ∈ M := by split_ifs <;> simp [hlc]
    have h₂ : (if i = d then β else 0) ∈ M := by split_ifs <;> simp [hβM]
    have := M.add_mem (M.sub_mem hmem h₂) h₁
    simpa using this
  · simp only [q, map_add, map_sub, map_mul, aeval_C, aeval_X_pow, hu, hβ]
    ring

section

variable {W C E : Type*} [CommRing W] [IsDomain W] [ValuationRing W] [CommRing C] [Algebra W C]
  [CommRing E] [Algebra C E] [Algebra W E] [IsScalarTower W C E]

/-- Every element of `E` is a root of a polynomial over `C` with a coefficient outside `ξ`. -/
theorem exists_aeval_eq_zero_coeff_notMem (hinj : Function.Injective (algebraMap C E))
    (hunit : ∀ {w : W}, w ≠ 0 → IsUnit (algebraMap W E w)) (ξ : Ideal C) [ξ.IsPrime]
    (hval : ∀ c : C, (∀ s ∉ ξ, s * c ≠ 0) → ∃ s ∉ ξ, ∃ t ∉ ξ, ∃ w : W, s * c = t * algebraMap W C w)
    (hint : ∀ z : E, ∃ w : W, w ≠ 0 ∧ IsIntegral C (algebraMap W E w * z)) (z : E) :
    ∃ p : C[X], (∃ i, p.coeff i ∉ ξ) ∧ aeval z p = 0 := by
  classical
  obtain ⟨w₀, hw₀, q, hq, hqz⟩ := hint z
  let p : C[X] := q.comp (Polynomial.C (algebraMap W C w₀) * X)
  have hpz : aeval z p = 0 := by
    simp only [p, aeval_comp, map_mul, aeval_C, aeval_X, ← IsScalarTower.algebraMap_apply]
    exact hqz
  have hlc : p.coeff q.natDegree = algebraMap W C w₀ ^ q.natDegree := by
    rw [comp_C_mul_X_coeff, hq.coeff_natDegree, one_mul]
  -- the coefficients which do not vanish at `ξ`, and their values
  have hval' (i : ℕ) : ∃ s ∉ ξ, ∃ t ∉ ξ, ∃ w : W, s * p.coeff i = t * algebraMap W C w := by
    by_cases h : ∀ s ∉ ξ, s * p.coeff i ≠ 0
    · exact hval _ h
    · push Not at h
      obtain ⟨s, hs, h⟩ := h
      exact ⟨s, hs, s, hs, 0, by rw [h, map_zero, mul_zero]⟩
  choose s hs t ht w hw using hval'
  let I := Finset.range (p.natDegree + 1)
  have hwd : w q.natDegree ≠ 0 := by
    intro h
    have := hw q.natDegree
    rw [h, map_zero, mul_zero, hlc] at this
    have h' := congrArg (algebraMap C E) this
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, map_zero,
      ((hunit hw₀).pow _).mul_left_eq_zero, map_eq_zero_iff _ hinj] at h'
    exact hs _ (h' ▸ ξ.zero_mem)
  have hdI : q.natDegree ∈ I := by
    by_contra h
    have h0 : p.coeff q.natDegree = 0 := coeff_eq_zero_of_natDegree_lt (by simpa [I] using h)
    have := hw q.natDegree
    rw [h0, mul_zero] at this
    have h' := congrArg (algebraMap C E) this
    rw [map_mul, ← IsScalarTower.algebraMap_apply, map_zero, eq_comm,
      (hunit hwd).mul_left_eq_zero, map_eq_zero_iff _ hinj] at h'
    exact ht _ (h' ▸ ξ.zero_mem)
  obtain ⟨c, hc, hcdvd⟩ := GaussValuation.exists_mem_forall_dvd (I.image w)
    ⟨_, Finset.mem_image_of_mem _ hdI⟩
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
  have hwm : w m ≠ 0 := fun h ↦ hwd <| by
    have := hcdvd _ (Finset.mem_image_of_mem _ hdI)
    rwa [h, zero_dvd_iff] at this
  have hcdvd' (i : ℕ) : ∃ e : W, i ∈ I → w i = w m * e := by
    by_cases hi : i ∈ I
    · obtain ⟨e, he⟩ := hcdvd _ (Finset.mem_image_of_mem _ hi)
      exact ⟨e, fun _ ↦ he⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose e he using hcdvd'
  let S (i : ℕ) : C := ∏ j ∈ I.erase i, s j
  have hS {i : ℕ} (hi : i ∈ I) : (∏ j ∈ I, s j) = S i * s i := (Finset.prod_erase_mul _ _ hi).symm
  let r : C[X] := ∑ i ∈ I, Polynomial.C (S i * t i * algebraMap W C (e i)) * X ^ i
  have hr {i : ℕ} (hi : i ∈ I) : r.coeff i = S i * t i * algebraMap W C (e i) := by
    simp only [r, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right hj.symm)
        (fun h ↦ (h hi).elim), ite_eq_left rfl]
  have hem : e m = 1 := by
    have := he m hm
    exact (mul_left_cancel₀ hwm (by rw [← this, mul_one])).symm
  refine ⟨r, ⟨m, ?_⟩, ?_⟩
  · rw [hr hm, hem, map_one, mul_one]
    have hSm : S m ∉ ξ := fun h ↦ by
      obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (p := ξ)).mp h
      exact hs j hj
    exact fun h ↦ ((‹ξ.IsPrime›.mem_or_mem h).elim hSm (ht m))
  · have hmain : algebraMap W E (w m) * aeval z r = algebraMap C E (∏ j ∈ I, s j) * aeval z p := by
      rw [aeval_eq_sum_range (p := p)]
      simp only [r, map_sum, map_mul, aeval_C, aeval_X_pow, Finset.mul_sum, Algebra.smul_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h₁ := congrArg (algebraMap C E) (hw i)
      rw [he i hi] at h₁
      simp only [map_mul, ← IsScalarTower.algebraMap_apply] at h₁
      rw [hS hi, map_mul, ← IsScalarTower.algebraMap_apply]
      linear_combination (-algebraMap C E (S i) * z ^ i) * h₁
    rw [hpz, mul_zero] at hmain
    exact (hunit hwm).mul_right_eq_zero.mp hmain

open scoped Pointwise in
/-- **Trivial inertia.** See the module docstring. -/
theorem exists_mem_span_smul_sub {K : Type*} [Field K] [IsAlgClosed K] [Algebra W K]
    [IsFractionRing W K] [Algebra K E] [IsScalarTower W K E]
    (hinj : Function.Injective (algebraMap C E)) (ξ : Ideal C) [ξ.IsPrime]
    (hval : ∀ c : C, (∀ s ∉ ξ, s * c ≠ 0) → ∃ s ∉ ξ, ∃ t ∉ ξ, ∃ w : W, s * c = t * algebraMap W C w)
    (hint : ∀ z : E, ∃ w : W, w ≠ 0 ∧ IsIntegral C (algebraMap W E w * z))
    {G : Type*} [Group G] [Finite G] [MulSemiringAction G E] [SMulCommClass G C E]
    [SMulCommClass G K E] (hG : IsUnit (Nat.card G : W)) (σ : G)
    (hfree : Ideal.span (Set.range fun x : E ↦ σ • x - x) = ⊤) :
    ∃ s ∉ ξ, algebraMap C (integralClosure C E) s ∈
      Ideal.span (Set.range fun x : integralClosure C E ↦ σ • x - x) := by
  classical
  have hunit {w : W} (hw : w ≠ 0) : IsUnit (algebraMap W E w) := by
    rw [IsScalarTower.algebraMap_apply W K E]
    exact (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective W K)).mpr hw)).map _
  let N := integralClosure C E
  let J : Ideal N := Ideal.span (Set.range fun x : N ↦ σ • x - x)
  by_contra! H
  -- a prime `M` of `N` over `ξ` which contains `J`
  obtain ⟨M₀, hM₀, hJM₀, hdisj⟩ := Ideal.exists_le_prime_disjoint J
    (ξ.primeCompl.map (algebraMap C N)) (Set.disjoint_left.mpr (by
      rintro _ h ⟨s, hs, rfl⟩
      exact H s hs h))
  obtain ⟨M, hM₀M, hM, hMξ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime ξ M₀
    fun s hs ↦ by
      by_contra h
      exact Set.disjoint_left.mp hdisj hs ⟨s, h, rfl⟩
  have hJM : J ≤ M := hJM₀.trans hM₀M
  have hMξ' (s : C) : algebraMap C N s ∈ M ↔ s ∈ ξ := SetLike.ext_iff.mp hMξ s
  -- a prime `𝔫` of `E` below `M`, its residue field `L`, and a valuation ring `V` centered in `M`
  have hNE : Function.Injective (algebraMap N E) := Subtype.val_injective
  obtain ⟨𝔫, h𝔫, -, h𝔫d⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal E)
    (M.primeCompl.map (algebraMap N E)) (Set.disjoint_left.mpr (by
      rintro _ h ⟨s, hs, rfl⟩
      have h0 : s = 0 := hNE ((Ideal.mem_bot.mp h).trans (map_zero _).symm)
      exact hs (h0 ▸ M.zero_mem)))
  have h𝔫M {x : N} (hx : (x : E) ∈ 𝔫) : x ∈ M := by
    by_contra h
    exact Set.disjoint_left.mp h𝔫d hx ⟨x, h, rfl⟩
  let L := 𝔫.ResidueField
  let ev : E →+* L := algebraMap E L
  have hev (x : E) : ev x = 0 ↔ x ∈ 𝔫 := 𝔫.algebraMap_residueField_eq_zero
  obtain ⟨V, g, hg, hgM⟩ := exists_valuationSubring_comap (ev.comp (algebraMap N E)) M
    fun x hx ↦ h𝔫M ((hev _).mp hx)
  have hone {x : N} (hx : x ∉ M) : V.valuation (ev x) = 1 := by
    rw [show ev x = g x from (hg x).symm, ← V.valuation_eq_one_iff (g x)]
    by_contra h
    exact hx (hgM ▸ h)
  have hlt {x : N} (hx : x ∈ M) : V.valuation (ev x) < 1 := by
    rw [show ev x = g x from (hg x).symm, ← V.valuation_lt_one_iff]
    rw [← hgM] at hx
    exact hx
  let κ : K →+* L := ev.comp (algebraMap K E)
  have hκ {w : K} (hw : w ≠ 0) : V.valuation (κ w) ≠ 0 :=
    (V.valuation.ne_zero_iff).mpr ((map_ne_zero κ).mpr hw)
  -- elements of `C` have values in the value group of `K`
  have hvalC (c : C) (hc : ev (algebraMap C E c) ≠ 0) : ∃ w : K, w ≠ 0 ∧
      V.valuation (ev (algebraMap C E c)) = V.valuation (ev (algebraMap K E w)) := by
    have hC (s : C) : ((algebraMap C N s : N) : E) = algebraMap C E s := rfl
    obtain ⟨s, hs, t, ht, w, hw⟩ := hval c fun s hs h0 ↦ by
      have : ev (algebraMap C E s) * ev (algebraMap C E c) = 0 := by
        rw [← map_mul, ← map_mul, h0, map_zero, map_zero]
      have h1 := hone (mt (hMξ' s).mp hs)
      rw [hC, (mul_eq_zero.mp this).resolve_right hc, map_zero] at h1
      exact zero_ne_one h1
    have h₁ := congrArg (fun x ↦ V.valuation (ev (algebraMap C E x))) hw
    have hs1 := hone (mt (hMξ' s).mp hs)
    have ht1 := hone (mt (hMξ' t).mp ht)
    rw [hC] at hs1 ht1
    simp only [map_mul, hs1, ht1, one_mul] at h₁
    refine ⟨algebraMap W K w, fun h ↦ ?_, ?_⟩
    · rw [map_eq_zero_iff _ (IsFractionRing.injective W K)] at h
      rw [h, map_zero, map_zero, map_zero, map_zero, map_eq_zero] at h₁
      exact hc h₁
    · rw [h₁, ← IsScalarTower.algebraMap_apply W C E, ← IsScalarTower.algebraMap_apply W K E]
  have hroot := exists_aeval_eq_zero_coeff_notMem hinj hunit ξ hval hint
  -- hence so does every element of `E`
  have hvalE (z : E) (hz : ev z ≠ 0) : ∃ w : K, w ≠ 0 ∧
      V.valuation (ev z) = V.valuation (ev (algebraMap K E w)) := by
    obtain ⟨p, ⟨i, hi⟩, hp⟩ := hroot z
    let q := p.map (ev.comp (algebraMap C E))
    have hq : q ≠ 0 := fun h ↦ by
      have : ev (algebraMap C E (p.coeff i)) = 0 := by
        have := congrArg (coeff · i) h
        simpa [q] using this
      exact hi ((hMξ' _).mp (h𝔫M ((hev _).mp this)))
    have hqz : q.eval (ev z) = 0 := by
      rw [eval_map, ← hom_eval₂]
      exact (congrArg ev hp).trans (map_zero _)
    obtain ⟨i, j, hij, hqi, hqj, h⟩ :=
        _root_.SectionConjecture.exists_valuation_coeff_eq_mul_pow V.valuation hq
      hz hqz
    simp only [q, coeff_map] at hqi hqj h
    obtain ⟨a, ha, hai⟩ := hvalC _ hqi
    obtain ⟨b, hb, hbj⟩ := hvalC _ hqj
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (Nat.sub_pos_of_lt hij)
    refine ⟨w, fun h0 ↦ ?_, ?_⟩
    · rw [h0, zero_pow (Nat.sub_pos_of_lt hij).ne', eq_comm, div_eq_zero_iff] at hw
      exact hw.elim ha hb
    · have hb' := hκ hb
      change _ = V.valuation (κ a) at hai
      change _ = V.valuation (κ b) at hbj
      change _ = V.valuation (κ w)
      refine (pow_left_inj₀ zero_le zero_le (Nat.sub_pos_of_lt hij).ne').mp ?_
      rw [← map_pow V.valuation (κ w), ← map_pow κ, hw, map_div₀, map_div₀, eq_div_iff hb', ← hai,
        ← hbj, mul_comm]
      exact h.symm
  -- the element `z`
  obtain ⟨x, hx⟩ : ∃ x : E, σ • x - x ∉ 𝔫 := by
    by_contra! h
    refine h𝔫.ne_top (top_unique (hfree ▸ Ideal.span_le.mpr ?_))
    rintro _ ⟨x, rfl⟩
    exact h x
  let m := orderOf σ
  have hm : 0 < m := orderOf_pos σ
  obtain ⟨w, hw, hzw⟩ := hvalE (σ • x - x) (mt (hev _).mp hx)
  let u : E := algebraMap K E w⁻¹ * (σ • x - x)
  have hu1 : V.valuation (ev u) = 1 := by
    change _ = V.valuation (κ w) at hzw
    change V.valuation (ev (algebraMap K E w⁻¹ * (σ • x - x))) = 1
    rw [map_mul, map_mul, hzw]
    change V.valuation (κ w⁻¹) * _ = 1
    rw [map_inv₀, map_inv₀, inv_mul_cancel₀ (hκ hw)]
  have hsum : ∑ k ∈ Finset.range m, σ ^ k • u = 0 := by
    have (k : ℕ) : σ ^ k • u = algebraMap K E w⁻¹ * (σ ^ (k + 1) • x - σ ^ k • x) := by
      simp only [u]
      rw [smul_mul', smul_algebraMap, smul_sub, smul_smul, pow_succ]
    simp only [this, ← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ σ ^ k • x)]
    rw [pow_orderOf_eq_one, pow_zero, sub_self, mul_zero]
  -- `u` is a fraction of elements of `N ∖ M`
  obtain ⟨p, ⟨i, hi⟩, hp⟩ := hroot u
  obtain ⟨b, b', hb, hbb'⟩ := exists_mul_eq_of_aeval_eq_zero hNE
    (fun z hz ↦ ⟨⟨z, isIntegral_trans (A := N) z hz⟩, rfl⟩) M u (p.map (algebraMap C N))
    ⟨i, by rwa [coeff_map, hMξ']⟩ (by rwa [aeval_map_algebraMap])
  have hbval : V.valuation (ev b') = V.valuation (ev b) := by
    rw [show ((b' : N) : E) = b * u from hb, map_mul, map_mul, hu1, mul_one]
  have hbM : b ∉ M ∧ b' ∉ M := by
    rcases hbb' with h | h
    · exact ⟨h, fun h' ↦ (hlt h').ne (hbval.trans (hone h))⟩
    · exact ⟨fun h' ↦ (hlt h').ne (hbval.symm.trans (hone h)), h⟩
  -- `σ` acts trivially modulo `M`
  have htriv (k : ℕ) (y : N) : σ ^ k • y - y ∈ M := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : σ • (σ ^ k • y) - σ ^ k • y ∈ M := hJM (Ideal.subset_span ⟨_, rfl⟩)
      have := M.add_mem h ih
      rwa [sub_add_sub_cancel, smul_smul, ← pow_succ'] at this
  have htriv' (k : ℕ) {y : N} (hy : y ∉ M) : σ ^ k • y ∉ M := fun h ↦ hy <| by
    simpa using M.sub_mem h (htriv k y)
  let B : N := ∏ k ∈ Finset.range m, σ ^ k • b
  have hσB : σ • B = B := by
    simp only [B, Finset.smul_prod', smul_smul, ← pow_succ']
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hm', Finset.prod_range_succ, Finset.prod_range_succ', ← Nat.succ_eq_add_one, ← hm',
      pow_orderOf_eq_one, pow_zero]
  have hσB' (k : ℕ) : σ ^ k • B = B := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hσB, ih]
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let y : N := (∏ k ∈ Finset.range m', σ ^ (k + 1) • b) * b'
  have hyM : y ∉ M := fun h ↦ by
    rcases hM.mem_or_mem h with h | h
    · obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (p := M)).mp h
      exact htriv' _ hbM.1 hk
    · exact hbM.2 h
  have hyu : (y : E) = B * u := by
    have : (B : N) = (∏ k ∈ Finset.range m', σ ^ (k + 1) • b) * b := by
      simp only [B]
      rw [hm', Finset.prod_range_succ', pow_zero, one_smul]
    rw [this]
    change algebraMap N E (_ * b') = algebraMap N E (_ * b) * u
    rw [map_mul, map_mul, hb, mul_assoc]
  have hysum : ∑ k ∈ Finset.range m, σ ^ k • y = 0 := by
    apply hNE
    rw [map_sum, map_zero]
    have (k : ℕ) : algebraMap N E (σ ^ k • y) = B * σ ^ k • u := by
      change σ ^ k • (y : E) = _
      rw [hyu, smul_mul', ← integralClosure.coe_smul, hσB']
    simp only [this, ← Finset.mul_sum, hsum, mul_zero]
  have hmy : (m : N) * y ∈ M := by
    have h : ∑ k ∈ Finset.range m, (σ ^ k • y - y) ∈ M := M.sum_mem fun k _ ↦ htriv k y
    rw [Finset.sum_sub_distrib, hysum, Finset.sum_const, Finset.card_range, zero_sub,
      neg_mem_iff, nsmul_eq_mul] at h
    exact h
  have hmM := (hM.mem_or_mem hmy).resolve_right hyM
  obtain ⟨l, hl⟩ := orderOf_dvd_natCard σ
  have hcard : ((Nat.card G : W) : W) ∈ ((M.comap (algebraMap C N)).comap (algebraMap W C)) := by
    rw [Ideal.mem_comap, Ideal.mem_comap, map_natCast, map_natCast, hl, Nat.cast_mul]
    exact M.mul_mem_right _ hmM
  exact (Ideal.IsPrime.ne_top (I := (M.comap (algebraMap C N)).comap (algebraMap W C))
    inferInstance) (Ideal.eq_top_of_isUnit_mem _ hcard hG)

end

end SectionConjecture.Standard.CoverSpecialization
