import SectionConjecture.Standard.PadicGaloisValueGroup

/-!
# Residue characteristic `p` from the absolute Galois group of a `p`-adic field

Let `k` be a finite extension of `ℚ_p` and `E` a field of characteristic `0` with `G_E ≅ G_k`. A
henselian valuation of `E` whose value group `Γ` is not `q`-divisible for some prime `q ≠ p` has
residue characteristic `p` (`valuation_natCast_lt_one_of_galois_equiv`). The proof counts `p`-th
power classes.

Suppose that `p` is a unit of the valuation ring. Let `E₁ / E` and `k₁ / k` be corresponding finite
extensions that contain the `p`-th roots of unity, and `Γ₁ ⊇ Γ` the value group of `E₁`.

* `Γ₁` is not `q`-divisible either: if `γ ∈ Γ` is not in `q Γ` and `γ = q ^ s δ` with `δ ∈ Γ₁`,
  the classes of `i δ`, `0 ≤ i < q ^ s`, in `Γ₁ / Γ` are distinct, so `q ^ s ≤ [E₁ : E]`
  (`exists_valuation_ne_pow`).
* Let `y ∈ E₁` have value not in `q Γ₁`, and let `E₂ = E₁(t)` with `t ^ q = y`. An element of `E₂`
  is a sum of terms `a_i t ^ i`, `0 ≤ i < q`, `a_i ∈ E₁`, of distinct values. So it is
  `a_i t ^ i (1 + m)` for some `i`, with `m` in the maximal ideal. By Hensel's lemma `1 + m` is a
  `p`-th power, and `t` is an element of `E₁` times a `p`-th power, as `q` is prime to `p`. Hence
  `E₁ˣ → E₂ˣ / p` is onto (`exists_eq_mul_pow_of_pow_eq`).
* By Kummer theory `#(E_iˣ / p) = #(k_iˣ / p) = p ^ (2 + [k_i : ℚ_p])`, where `k₂` corresponds to
  `E₂`. This is larger for `i = 2` than for `i = 1`: a contradiction.

This replaces Steps 1.3–1.5 of L. Gitin, J. Koenigsmann and B. Stock, arXiv:2602.08095v2, §5,
pp. 76–79, which show the same for the canonical henselian valuation.
-/

open Module IntermediateField Polynomial IsLocalRing

namespace SectionConjecture.Standard

section Valuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {V : ValuationSubring K} {W : ValuationSubring L}

/-- A finite sum whose nonzero terms have distinct values is one of its terms times `1 + m` with
`m` of value less than `1`. -/
theorem exists_sum_eq_mul_one_add {ι : Type*} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → W.valuation (f i) = W.valuation (f j) → i = j)
    (h0 : ∃ i ∈ s, f i ≠ 0) :
    ∃ j ∈ s, f j ≠ 0 ∧ ∃ m : L, W.valuation m < 1 ∧ ∑ i ∈ s, f i = f j * (1 + m) := by
  classical
  obtain ⟨i, hi, hi0⟩ := h0
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun j ↦ W.valuation (f j)) ⟨i, hi⟩
  have hvj : 0 < W.valuation (f j) :=
    ((Valuation.pos_iff _).2 hi0).trans_le (hmax i hi)
  have hj0 : f j ≠ 0 := (Valuation.pos_iff _).1 hvj
  refine ⟨j, hj, hj0, (∑ i ∈ s.erase j, f i) / f j, ?_, ?_⟩
  · rw [map_div₀, div_lt_one₀ hvj]
    refine Valuation.map_sum_lt _ hvj.ne' fun l hl ↦ ?_
    obtain ⟨hlj, hls⟩ := Finset.mem_erase.1 hl
    exact lt_of_le_of_ne (hmax l hls) fun h ↦ hlj (hf j hj l hls hj0 h.symm).symm
  · rw [mul_add, mul_one, mul_div_cancel₀ _ hj0, Finset.add_sum_erase _ _ hj]

/-- If no `w(t) ^ i` with `0 < i < n` is the value of an element of `K`, the nonzero terms
`a_i t ^ i`, `0 ≤ i < n`, `a_i ∈ K`, have distinct values. -/
theorem eq_of_valuation_mul_pow_eq {t : L} (ht : t ≠ 0) {n : ℕ}
    (h : ∀ i, 0 < i → i < n → ∀ c : K, W.valuation t ^ i ≠ W.valuation (algebraMap K L c))
    (a : ℕ → K) {i j : ℕ} (hi : i < n) (hj : j < n) (h0 : algebraMap K L (a i) * t ^ i ≠ 0)
    (hij : W.valuation (algebraMap K L (a i) * t ^ i) =
      W.valuation (algebraMap K L (a j) * t ^ j)) : i = j := by
  have key : ∀ i j : ℕ, i < j → j < n → algebraMap K L (a j) * t ^ j ≠ 0 →
      W.valuation (algebraMap K L (a i) * t ^ i) =
        W.valuation (algebraMap K L (a j) * t ^ j) → False := by
    intro i j hij hj h0 he
    have ha : W.valuation (algebraMap K L (a j)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul h0)
    have hvt : W.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    refine h (j - i) (by omega) (by omega) (a i / a j) ?_
    rw [map_div₀, map_div₀, eq_div_iff ha]
    refine mul_right_cancel₀ (pow_ne_zero i hvt) ?_
    rw [map_mul, map_mul, map_pow, map_pow] at he
    rw [he, mul_right_comm, ← pow_add, Nat.sub_add_cancel hij.le, mul_comm]
  have h0' : algebraMap K L (a j) * t ^ j ≠ 0 := by
    rw [← Valuation.ne_zero_iff W.valuation, ← hij]
    exact (Valuation.ne_zero_iff _).2 h0
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact (key i j hlt hj h0' hij).elim
  · rfl
  · exact (key j i hlt hi h0 hij.symm).elim

/-- If no `w(t) ^ i` with `0 < i < n` is the value of an element of `K`, then `n ≤ [L : K]`. -/
theorem le_finrank_of_forall_valuation_pow_ne [FiniteDimensional K L] {t : L} (ht : t ≠ 0) {n : ℕ}
    (h : ∀ i, 0 < i → i < n → ∀ c : K, W.valuation t ^ i ≠ W.valuation (algebraMap K L c)) :
    n ≤ finrank K L := by
  have hli : LinearIndependent K fun i : Fin n ↦ t ^ (i : ℕ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra! hne
    obtain ⟨i, hi⟩ := hne
    let a : ℕ → K := fun j ↦ if hj : j < n then g ⟨j, hj⟩ else 0
    have ha (j : Fin n) : a j = g j := by simp [a]
    have hterm (j : Fin n) (hj : g j ≠ 0) : algebraMap K L (a j) * t ^ (j : ℕ) ≠ 0 := by
      rw [ha]
      exact mul_ne_zero ((_root_.map_ne_zero _).2 hj) (pow_ne_zero _ ht)
    obtain ⟨j, -, hj, m, hm, hsum⟩ := exists_sum_eq_mul_one_add (W := W) Finset.univ
      (fun j : Fin n ↦ algebraMap K L (a j) * t ^ (j : ℕ))
      (fun j _ l _ hj hjl ↦ Fin.ext (eq_of_valuation_mul_pow_eq ht h a j.2 l.2 hj hjl))
      ⟨i, Finset.mem_univ _, hterm i hi⟩
    have h0 : ∑ j : Fin n, algebraMap K L (a j) * t ^ (j : ℕ) = 0 := by
      rw [← hg]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ha, Algebra.smul_def]
    rw [h0, eq_comm, mul_eq_zero, or_iff_right hj] at hsum
    have hm1 : m = -1 := by linear_combination hsum
    rw [hm1, Valuation.map_neg, map_one] at hm
    exact lt_irrefl _ hm
  simpa using hli.fintype_card_le_finrank

/-- Let `x ∈ K` have a value that is not a `q`-th power in the value group of `K`, and let
`w(t) ^ (q ^ s) = w(x)`. Then no `w(t) ^ i` with `0 < i < q ^ s` is the value of an element
of `K`. -/
theorem valuation_pow_ne_of_pow_eq (hVW : W.comap (algebraMap K L) = V) {q : ℕ} (hq : q.Prime)
    {x : K} (hx0 : x ≠ 0) (hx : ∀ y : K, V.valuation x ≠ V.valuation y ^ q) {t : L} {s : ℕ}
    (ht : W.valuation t ^ q ^ s = W.valuation (algebraMap K L x)) (i : ℕ) (hi0 : 0 < i)
    (hi : i < q ^ s) (c : K) : W.valuation t ^ i ≠ W.valuation (algebraMap K L c) := by
  intro h
  obtain ⟨r, j, hj, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi0.ne' q hq.ne_one
  have hj0 : 0 < j := Nat.pos_of_mul_pos_left hi0
  have hrs : r < s := by
    refine (Nat.pow_lt_pow_iff_right hq.one_lt).1 (lt_of_le_of_lt ?_ hi)
    exact Nat.le_mul_of_pos_right _ hj0
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hrs
  have hinj {a b : K} (hab : W.valuation (algebraMap K L a) = W.valuation (algebraMap K L b)) :
      V.valuation a = V.valuation b :=
    le_antisymm
      (not_lt.1 fun hlt ↦ ((valuation_algebraMap_lt_iff hVW _ _).2 hlt).ne' hab)
      (not_lt.1 fun hlt ↦ ((valuation_algebraMap_lt_iff hVW _ _).2 hlt).ne hab)
  -- `v(x) ^ j` is a `q`-th power
  have h1 : V.valuation (x ^ j) = V.valuation (c ^ q ^ u) ^ q := by
    rw [← map_pow]
    apply hinj
    rw [map_pow, map_pow, ← ht, map_pow, map_pow, map_pow, map_pow, ← h]
    simp only [← pow_mul]
    congr 1
    ring
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hq.ne_zero), map_zero, zero_pow hq.ne_zero, map_eq_zero] at h1
    exact pow_ne_zero _ hx0 h1
  have hcop : IsCoprime (j : ℤ) q :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hj).symm
  obtain ⟨a, b, hab⟩ := hcop
  refine hx ((c ^ q ^ u) ^ a * x ^ b) ?_
  have hvx : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  calc V.valuation x = V.valuation x ^ (a * j + b * q) := by rw [hab, zpow_one]
    _ = V.valuation (x ^ j) ^ a * (V.valuation x ^ b) ^ q := by
      rw [zpow_add₀ hvx, mul_comm a, zpow_mul, zpow_mul, map_pow, zpow_natCast, zpow_natCast]
    _ = V.valuation ((c ^ q ^ u) ^ a * x ^ b) ^ q := by
      rw [h1, map_mul, map_zpow₀, map_zpow₀, mul_pow]
      congr 1
      rw [← zpow_natCast _ q, ← zpow_natCast _ q, ← zpow_mul, ← zpow_mul, mul_comm]

/-- If the value group of `V` is not `q`-divisible, neither is that of a valuation ring `W` over
`V` in a finite extension. -/
theorem exists_valuation_ne_pow [FiniteDimensional K L] (hVW : W.comap (algebraMap K L) = V)
    {q : ℕ} (hq : q.Prime) {x : K} (hx0 : x ≠ 0)
    (hx : ∀ y : K, V.valuation x ≠ V.valuation y ^ q) :
    ∃ y : L, y ≠ 0 ∧ ∀ z : L, W.valuation y ≠ W.valuation z ^ q := by
  by_contra! h
  have hx0' : algebraMap K L x ≠ 0 := (_root_.map_ne_zero _).2 hx0
  have key (s : ℕ) : ∃ t : L, t ≠ 0 ∧
      W.valuation t ^ q ^ s = W.valuation (algebraMap K L x) := by
    induction s with
    | zero => exact ⟨_, hx0', by rw [pow_zero, pow_one]⟩
    | succ s ih =>
      obtain ⟨t, ht0, ht⟩ := ih
      obtain ⟨z, hz⟩ := h t ht0
      refine ⟨z, ?_, by rw [pow_succ', pow_mul, ← hz, ht]⟩
      rintro rfl
      rw [map_zero, zero_pow hq.ne_zero, map_eq_zero] at hz
      exact ht0 hz
  obtain ⟨t, ht0, ht⟩ := key (finrank K L)
  exact absurd (le_finrank_of_forall_valuation_pow_ne (W := W) ht0
    (valuation_pow_ne_of_pow_eq hVW hq hx0 hx ht)) (not_le.2 (Nat.lt_pow_self hq.one_lt))

/-- In a henselian valuation ring in which `p` is a unit, `1 + m` is a `p`-th power for `m` in the
maximal ideal. -/
theorem exists_pow_eq_one_add_of_isUnit [HenselianLocalRing W] {p : ℕ} (hp : 2 ≤ p)
    (hpW : IsUnit (p : W)) {m : L} (hm : W.valuation m < 1) : ∃ u : L, u ^ p = 1 + m := by
  obtain ⟨b, hb⟩ := (hpW.pow 2).exists_right_inv
  let m' : W := ⟨m, (W.valuation_le_one_iff m).1 hm.le⟩
  have hm' : m' ∈ maximalIdeal W := (W.valuation_lt_one_iff m').2 hm
  obtain ⟨t, ht⟩ := exists_pow_eq_one_add_sq_mul hp (Ideal.mul_mem_left _ b hm')
  refine ⟨t, ?_⟩
  rw [← mul_assoc, hb, one_mul] at ht
  exact congrArg Subtype.val ht

/-- Let `L = K(t)` with `t ^ q = x ∈ K`, where the value of `x` is not a `q`-th power in the value
group of `K`, let `W` be a henselian valuation ring of `L` over `V`, and let `p ≠ q` be a prime that
is a unit in `W`. Then every element of `Lˣ` is an element of `Kˣ` times a `p`-th power. -/
theorem exists_eq_mul_pow_of_pow_eq [HenselianLocalRing W] (hVW : W.comap (algebraMap K L) = V)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hpW : IsUnit (p : W)) {x : K}
    (hx0 : x ≠ 0) (hx : ∀ y : K, V.valuation x ≠ V.valuation y ^ q) {t : L}
    (ht : t ^ q = algebraMap K L x) (hgen : Function.Surjective (aeval (R := K) t))
    {z : L} (hz : z ≠ 0) : ∃ c : K, c ≠ 0 ∧ ∃ u : L, z = algebraMap K L c * u ^ p := by
  have hx0' : algebraMap K L x ≠ 0 := (_root_.map_ne_zero _).2 hx0
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne_zero] at ht
    exact hx0' ht.symm
  have hval := valuation_pow_ne_of_pow_eq (W := W) hVW hq hx0 hx (t := t) (s := 1)
    (by rw [pow_one, ← map_pow, ht])
  rw [pow_one] at hval
  -- `z` is a sum of terms `a_i t ^ i` with `i < q`
  obtain ⟨g, rfl⟩ := hgen z
  have hmon : (X ^ q - C x : K[X]).Monic := monic_X_pow_sub_C x hq.ne_zero
  have hroot : aeval t (X ^ q - C x : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, ht, sub_self]
  have hdeg : (g %ₘ (X ^ q - C x)).natDegree < q := by
    have := natDegree_modByMonic_lt g hmon fun h ↦ by
      have := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at this
      exact hq.ne_zero this
    rwa [natDegree_X_pow_sub_C] at this
  have hsum : aeval t g =
      ∑ i ∈ Finset.range q, algebraMap K L ((g %ₘ (X ^ q - C x)).coeff i) * t ^ i := by
    rw [← aeval_modByMonic_eq_self_of_root hroot, aeval_eq_sum_range' hdeg]
    exact Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def _ _
  rw [hsum] at hz ⊢
  obtain ⟨i, hi, hi0, m, hm, he⟩ := exists_sum_eq_mul_one_add (W := W) (Finset.range q)
    (fun i ↦ algebraMap K L ((g %ₘ (X ^ q - C x)).coeff i) * t ^ i)
    (fun i hi j hj h0 hij ↦ eq_of_valuation_mul_pow_eq ht0 hval _ (Finset.mem_range.1 hi)
      (Finset.mem_range.1 hj) h0 hij) (Finset.exists_ne_zero_of_sum_ne_zero hz)
  rw [he]
  obtain ⟨u, hu⟩ := exists_pow_eq_one_add_of_isUnit hp.two_le hpW hm
  -- `t` is a power of `x` times a `p`-th power
  obtain ⟨a, b, hab⟩ : IsCoprime (q : ℤ) p :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hp).2 hqp)
  have ht' : t = algebraMap K L (x ^ a) * (t ^ b) ^ p := by
    rw [map_zpow₀, ← ht, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ ht0,
      mul_comm (q : ℤ), hab, zpow_one]
  refine ⟨(g %ₘ (X ^ q - C x)).coeff i * (x ^ a) ^ i,
    mul_ne_zero ((_root_.map_ne_zero (algebraMap K L)).1 (left_ne_zero_of_mul hi0))
      (pow_ne_zero _ (zpow_ne_zero _ hx0)), (t ^ b) ^ i * u, ?_⟩
  have hti : t ^ i = algebraMap K L ((x ^ a) ^ i) * ((t ^ b) ^ i) ^ p := by
    conv_lhs => rw [ht']
    rw [mul_pow, map_pow, pow_right_comm]
  rw [← hu, map_mul, mul_pow]
  linear_combination algebraMap K L ((g %ₘ (X ^ q - C x)).coeff i) * u ^ p * hti

/-- If every element of `Lˣ` is an element of `Kˣ` times an `n`-th power, then `#(Lˣ / n)` divides
`#(Kˣ / n)`. -/
theorem index_range_pow_dvd_of_forall_exists {n : ℕ}
    (h : ∀ z : L, z ≠ 0 → ∃ c : K, c ≠ 0 ∧ ∃ u : L, z = algebraMap K L c * u ^ n) :
    (powMonoidHom (α := Lˣ) n).range.index ∣ (powMonoidHom (α := Kˣ) n).range.index := by
  let φ : Kˣ →* Lˣ ⧸ (powMonoidHom (α := Lˣ) n).range :=
    (QuotientGroup.mk' _).comp (Units.map (algebraMap K L).toMonoidHom)
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨c, hc, u, hu⟩ := h z z.ne_zero
    refine ⟨Units.mk0 c hc, QuotientGroup.eq.2 ?_⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · rcases eq_or_ne n 0 with rfl | hn
      · refine ⟨1, ?_⟩
        rw [map_one, eq_comm, inv_mul_eq_one]
        exact Units.ext (by simpa using hu.symm)
      · rw [zero_pow hn, mul_zero] at hu
        exact (z.ne_zero hu).elim
    · refine ⟨Units.mk0 u hu0, ?_⟩
      rw [eq_inv_mul_iff_mul_eq]
      exact Units.ext hu.symm
  have hle : (powMonoidHom (α := Kˣ) n).range ≤ φ.ker := by
    rintro _ ⟨c, rfl⟩
    refine (QuotientGroup.eq_one_iff _).2 ⟨Units.map (algebraMap K L).toMonoidHom c, ?_⟩
    exact (map_pow _ c n).symm
  have hcard : φ.ker.index = (powMonoidHom (α := Lˣ) n).range.index := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hφ, Subgroup.card_top]
    rfl
  rw [← hcard]
  exact Subgroup.index_dvd_of_le hle

end Valuation

/-- **The residue characteristic in the Galois characterization of p-adically closed fields.** Let
the absolute Galois group of `E` be isomorphic to that of a finite extension `k` of `ℚ_p`. A
henselian valuation of `E` whose value group is not `q`-divisible for some prime `q ≠ p` has residue
characteristic `p`. -/
theorem valuation_natCast_lt_one_of_galois_equiv {p : ℕ} [Fact p.Prime] {k N E M : Type*} [Field k]
    [Field N] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N]
    [Algebra.IsAlgebraic k N] [Field E] [CharZero E] [Field M] [Algebra E M] [IsAlgClosed M]
    [Algebra.IsAlgebraic E M] (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e)
    (he' : Continuous e.symm) (V : ValuationSubring E) [HenselianLocalRing V] {q : ℕ}
    (hq : q.Prime) (hqp : q ≠ p) {x : E} (hx0 : x ≠ 0)
    (hx : ∀ y : E, V.valuation x ≠ V.valuation y ^ q) : V.valuation (p : E) < 1 := by
  by_contra hpV
  have hp : p.Prime := Fact.out
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  have : NeZero (p : M) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  have : NeZero (p : N) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  have : IsAlgClosure k N := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure E M := ⟨inferInstance, inferInstance⟩
  have : Normal k N := IsAlgClosure.normal k N
  have : Normal E M := IsAlgClosure.normal E M
  have : IsGalois k N := ⟨⟩
  have : IsGalois E M := ⟨⟩
  -- `k₁ / k` finite such that `k₁` and the corresponding `E₁` contain the `p`-th roots of unity
  obtain ⟨k₀, _, hk₀⟩ := exists_finite_forall_pow_eq_one_mem (k := k) (N := N) hp.ne_zero
  obtain ⟨E₀, _, hE₀⟩ := exists_finite_forall_pow_eq_one_mem (k := E) (N := M) hp.ne_zero
  obtain ⟨k₀', _, -, hk₀'⟩ := exists_corresponding_field e.symm he' E₀
  let k₁ := k₀ ⊔ k₀'
  obtain ⟨E₁, _, hr₁, hE₁⟩ := exists_corresponding_field e he k₁
  have hμk₁ : ∀ ζ : N, ζ ^ p = 1 → ζ ∈ k₁ := fun ζ hζ ↦ (le_sup_left : k₀ ≤ k₁) (hk₀ ζ hζ)
  have hμE₁ : ∀ ζ : M, ζ ^ p = 1 → ζ ∈ E₁ := by
    have hle : E₀ ≤ E₁ := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E₁, le_iff_le, hE₁]
      intro σ hσ
      have h1 : e σ ∈ k₀'.fixingSubgroup :=
        fixingSubgroup_antitone (le_sup_right : k₀' ≤ k₁) hσ
      rw [hk₀'] at h1
      simpa using h1
    exact fun ζ hζ ↦ hle (hE₀ ζ hζ)
  -- the valuation on `E₁`, and `E₂ = E₁(t)` with `t ^ q = y`
  obtain ⟨V₁, hV₁⟩ := OAI.RingTheory.LogValuation.exists_subring_extension V (algebraMap E E₁)
  have : HenselianLocalRing V₁ := henselianLocalRing_of_comap_eq hV₁
  obtain ⟨y, hy0, hy⟩ := exists_valuation_ne_pow hV₁ hq hx0 hx
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (y : M) hq.pos
  have htint : IsIntegral E₁ t := Algebra.IsIntegral.isIntegral t
  have : FiniteDimensional E₁ E₁⟮t⟯ := adjoin.finiteDimensional htint
  have : FiniteDimensional E E₁⟮t⟯ := .trans E E₁ E₁⟮t⟯
  let E₂ : IntermediateField E M := E₁⟮t⟯.restrictScalars E
  have : FiniteDimensional E E₂ := ‹FiniteDimensional E E₁⟮t⟯›
  have h₁₂ : E₁ ≤ E₂ := fun z hz ↦ (E₁⟮t⟯).algebraMap_mem ⟨z, hz⟩
  obtain ⟨V₂, hV₂⟩ := OAI.RingTheory.LogValuation.exists_subring_extension V₁
    (algebraMap E₁ E₁⟮t⟯)
  have : HenselianLocalRing V₂ := henselianLocalRing_of_comap_eq hV₂
  let t' : E₁⟮t⟯ := AdjoinSimple.gen E₁ t
  have ht' : t' ^ q = algebraMap E₁ E₁⟮t⟯ y := Subtype.ext ht
  have ht0 : t' ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne_zero, eq_comm, map_eq_zero] at ht'
    exact hy0 ht'
  -- `[E₂ : E₁] ≥ q`
  have hqr : q ≤ finrank E₁ E₁⟮t⟯ := by
    have h := valuation_pow_ne_of_pow_eq (W := V₂) hV₂ hq hy0 hy (t := t') (s := 1)
      (by rw [pow_one, ← map_pow, ht'])
    rw [pow_one] at h
    exact le_finrank_of_forall_valuation_pow_ne ht0 h
  -- `p` is a unit, so `E₁ˣ → E₂ˣ / p` is onto
  have hpV₂ : IsUnit (p : V₂) := by
    have h1 : IsUnit (p : V) := by
      by_contra h
      exact hpV ((V.valuation_lt_one_iff (p : V)).1 h)
    have h2 := (h1.map (FundamentalInequality.toMap hV₁)).map (FundamentalInequality.toMap hV₂)
    rwa [map_natCast, map_natCast] at h2
  have hgen : Function.Surjective (aeval (R := E₁) t') := by
    intro z
    obtain ⟨g, hg⟩ := (adjoin.powerBasis htint).exists_eq_aeval' z
    exact ⟨g, hg.symm⟩
  have hdvd := index_range_pow_dvd_of_forall_exists fun z hz ↦
    exists_eq_mul_pow_of_pow_eq hV₂ hp hq hqp hpV₂ hy0 hy ht' hgen (z := z) hz
  -- the corresponding `p`-adic fields
  obtain ⟨k₂, _, hr₂, hk₂⟩ := exists_corresponding_field e.symm he' E₂
  have hE₂ : E₂.fixingSubgroup = k₂.fixingSubgroup.comap e.toMonoidHom := by
    rw [hk₂]
    ext σ
    simp
  have hk₁₂ : k₁ ≤ k₂ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup k₂, le_iff_le, hk₂]
    intro σ hσ
    have h1 : e.symm σ ∈ E₁.fixingSubgroup := fixingSubgroup_antitone h₁₂ hσ
    rw [hE₁] at h1
    simpa using h1
  let alg (k' : IntermediateField k N) : Algebra ℚ_[p] k' :=
    ((algebraMap k k').comp (algebraMap ℚ_[p] k)).toAlgebra
  have tower (k' : IntermediateField k N) : IsScalarTower ℚ_[p] k k' :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] k₁ := .trans ℚ_[p] k k₁
  have : FiniteDimensional ℚ_[p] k₂ := .trans ℚ_[p] k k₂
  have hμk₂ : ∀ ζ : N, ζ ^ p = 1 → ζ ∈ k₂ := fun ζ hζ ↦ hk₁₂ (hμk₁ ζ hζ)
  have hμE₂ : ∀ ζ : M, ζ ^ p = 1 → ζ ∈ E₂ := fun ζ hζ ↦ h₁₂ (hμE₁ ζ hζ)
  obtain ⟨ζ₁, hζ₁⟩ := exists_isPrimitiveRoot_of_forall_mem hp.ne_zero hμk₁
  obtain ⟨ζ₂, hζ₂⟩ := exists_isPrimitiveRoot_of_forall_mem hp.ne_zero hμk₂
  have hi₁ := index_range_pow_eq_of_galois_equiv e he he' hE₁ hμk₁ hμE₁
  have hi₂ := index_range_pow_eq_of_galois_equiv e he he' hE₂ hμk₂ hμE₂
  rw [index_range_pow_of_padic (p := p) hp hζ₁, ite_eq_left rfl, ← pow_add] at hi₁
  rw [index_range_pow_of_padic (p := p) hp hζ₂, ite_eq_left rfl, ← pow_add] at hi₂
  have hdvd' : p ^ (2 + finrank ℚ_[p] k₂) ∣ p ^ (2 + finrank ℚ_[p] k₁) := by
    rw [← hi₁, ← hi₂]
    exact hdvd
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd'
  -- the degrees
  have hmul : finrank E E₁ * finrank E₁ E₁⟮t⟯ = finrank E E₂ := finrank_mul_finrank E E₁ E₁⟮t⟯
  have hn : finrank ℚ_[p] k₂ = finrank ℚ_[p] k₁ * finrank E₁ E₁⟮t⟯ := by
    rw [← finrank_mul_finrank ℚ_[p] k k₂, ← finrank_mul_finrank ℚ_[p] k k₁, hr₂, ← hr₁, ← hmul,
      mul_assoc]
  have hpos : 0 < finrank ℚ_[p] k₁ := finrank_pos
  have h2 := hq.two_le.trans hqr
  rw [hn] at hle
  nlinarith

end SectionConjecture.Standard
