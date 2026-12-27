import OAI.RingTheory.LogValuation.Extension
import SectionConjecture.Standard.HenselianModelComplete
import SectionConjecture.Standard.PadicRankExtension

/-!
# The value group of a p-adically closed field is a `ℤ`-group

The second part of "only if" in Prestel–Roquette, *Formally p-adic fields*, LNM 1050, Thm. 3.1,
p. 34. Let `ϖ` be the least value above `1`. If the value group `Γ` is not a `ℤ`-group, there are
a prime `ℓ` and `γ = v(a)` that is not in `ϖ ^ ℤ Γ ^ ℓ`. Extend `V` to a valuation ring `W` of
`K(α)`, where `α ^ ℓ = a`. The values of the terms of `∑ i < ℓ, cᵢ αⁱ` are distinct, so the sum is
in `W` only if all terms are. For `0 < i < ℓ` the value of `cᵢ αⁱ` is then below that of `p`,
since otherwise its `ℓ`-th power `v(cᵢ) ^ ℓ γ ^ i` would be a power of `ϖ`. So `W = V + p W`, and
`K(α)` is a proper extension of the same p-rank (`isDenseMod_of_pow_eq`).
-/

open IsLocalRing Polynomial

namespace SectionConjecture.Standard

section Group

variable {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ] {ϖ : Γ}

omit [IsOrderedMonoid Γ] in
/-- An ordered abelian group with least element `ϖ > 1` is a `ℤ`-group as soon as
`Γ = ϖ ^ ℤ Γ ^ ℓ` for every prime `ℓ`. -/
theorem isPresburgerGroup_of_forall_prime (h1 : 1 < ϖ) (hmin : ∀ γ : Γ, 1 < γ → ϖ ≤ γ)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ∀ γ : Γ, ∃ (k : ℤ) (δ : Γ), γ = ϖ ^ k * δ ^ ℓ) :
    IsPresburgerGroup Γ := by
  have key : ∀ n : ℕ, 0 < n → ∀ γ : Γ, ∃ (k : ℤ) (δ : Γ), γ = ϖ ^ k * δ ^ n := by
    intro n
    induction n using induction_on_primes with
    | zero => exact fun h ↦ absurd h (lt_irrefl 0)
    | one => exact fun _ γ ↦ ⟨0, γ, by simp⟩
    | prime_mul ℓ m hℓ ih =>
      intro hpos γ
      obtain ⟨k, δ, rfl⟩ := h ℓ hℓ γ
      obtain ⟨j, ε, rfl⟩ := ih (Nat.pos_of_mul_pos_left hpos) δ
      refine ⟨k + j * ℓ, ε, ?_⟩
      rw [mul_pow, ← pow_mul, mul_comm m ℓ, zpow_add, zpow_mul, zpow_natCast, mul_assoc]
  refine ⟨ϖ, h1, hmin, fun n hn γ ↦ ?_⟩
  obtain ⟨k, δ, rfl⟩ := key n hn γ
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h0 := Int.emod_nonneg k hn'.ne'
  have hlt := Int.emod_lt_of_pos k hn'
  refine ⟨(k % n).toNat, by omega, ϖ ^ (k / n) * δ, ?_⟩
  rw [mul_pow, ← mul_assoc, ← zpow_natCast ϖ (k % n).toNat, Int.toNat_of_nonneg h0,
    ← zpow_natCast (ϖ ^ (k / n)) n, ← zpow_mul, ← zpow_add, mul_comm (k / n), Int.emod_add_mul_ediv]

/-- The elements between `1` and a power of the least element `ϖ > 1` are powers of `ϖ`. -/
theorem exists_eq_pow_of_le (hmin : ∀ γ : Γ, 1 < γ → ϖ ≤ γ) (N : ℕ) {γ : Γ} (h1 : 1 ≤ γ)
    (hN : γ ≤ ϖ ^ N) : ∃ k : ℕ, γ = ϖ ^ k := by
  induction N with
  | zero => exact ⟨0, le_antisymm (by simpa using hN) (by simpa using h1)⟩
  | succ N ih =>
    rcases le_or_gt γ (ϖ ^ N) with h | h
    · exact ih h
    · refine ⟨N + 1, le_antisymm hN ?_⟩
      have := hmin (γ / ϖ ^ N) (one_lt_div'.2 h)
      rw [le_div_iff_mul_le] at this
      rwa [pow_succ']

omit [LinearOrder Γ] [IsOrderedMonoid Γ] in
/-- If a power `γ ^ i` with `0 < i < ℓ`, `ℓ` prime, lies in the subgroup `ϖ ^ ℤ Γ ^ ℓ`, then so
does `γ`. -/
theorem exists_eq_of_pow_eq {ℓ i : ℕ} (hℓ : ℓ.Prime) (hi : 0 < i) (hiℓ : i < ℓ) {γ δ : Γ} {k : ℤ}
    (h : γ ^ i = ϖ ^ k * δ ^ ℓ) : ∃ (k : ℤ) (δ : Γ), γ = ϖ ^ k * δ ^ ℓ := by
  obtain ⟨w, u, huw⟩ := Nat.isCoprime_iff_coprime.2
    ((Nat.coprime_of_lt_prime hi.ne' hiℓ hℓ).symm)
  refine ⟨k * w, δ ^ w * γ ^ u, ?_⟩
  calc γ = γ ^ (u * ℓ + w * i) := by rw [add_comm, huw, zpow_one]
    _ = (γ ^ i) ^ w * (γ ^ u) ^ ℓ := by
      rw [zpow_add, zpow_mul, zpow_natCast, mul_comm w, zpow_mul, zpow_natCast, mul_comm]
    _ = _ := by
      rw [h, mul_zpow, mul_pow, zpow_mul, ← mul_assoc]
      congr 2
      rw [← zpow_natCast δ, ← zpow_natCast (δ ^ w), ← zpow_mul, ← zpow_mul, mul_comm]

end Group

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {V : ValuationSubring K} {W : ValuationSubring L}

/-- If `V / nV` is finite, only finitely many values lie in `[v(n), 1)`: elements of `V` with
distinct values above `v(n)` are distinct modulo `n`. -/
theorem finite_valuation_le_of_finite_quotient {x : V} [Finite (V ⧸ Ideal.span {x})] :
    {γ : V.ValueGroup | V.valuation (x : K) ≤ γ ∧ γ < 1}.Finite := by
  have h : {γ : V.ValueGroup | V.valuation (x : K) < γ ∧ γ < 1}.Finite := by
    rw [← Set.finite_coe_iff]
    choose r hr using V.valuation_surjective
    have hrV (γ : {γ : V.ValueGroup | V.valuation (x : K) < γ ∧ γ < 1}) : r γ ∈ V := by
      rw [← V.valuation_le_one_iff, hr]
      exact γ.2.2.le
    refine Finite.of_injective
      (fun γ ↦ Ideal.Quotient.mk (Ideal.span {x}) ⟨r γ, hrV γ⟩) fun γ δ h ↦ Subtype.ext ?_
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
    obtain ⟨y, hy⟩ := h
    have hy' : (y : K) * x = r γ - r δ := congrArg Subtype.val hy
    have hlt : V.valuation (r γ - r δ) < V.valuation (r γ) := by
      rw [← hy', map_mul, hr]
      exact (mul_le_of_le_one_left' (V.valuation_le_one y)).trans_lt γ.2.1
    have := V.valuation.map_sub_eq_of_lt_left hlt
    rw [sub_sub_cancel, hr, hr] at this
    exact this.symm
  refine (h.insert (V.valuation (x : K))).subset fun γ hγ ↦ ?_
  rcases hγ.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨h, hγ.2⟩

/-- The value group of a p-valuation has a least element `ϖ > 1`, and `v(p)⁻¹` is at most a power
of `ϖ`. -/
theorem IsPValuation.exists_least {p d : ℕ} (hp : p.Prime) (hV : IsPValuation p d V) :
    ∃ ϖ : V.ValueGroupˣ, 1 < ϖ ∧ (∀ γ : V.ValueGroupˣ, 1 < γ → ϖ ≤ γ) ∧
      ∃ N : ℕ, (V.valuation (p : K))⁻¹ ≤ ((ϖ ^ N : V.ValueGroupˣ) : V.ValueGroup) := by
  have := hV.charZero
  have := (finite_and_not_isUnit_of_natCard_eq hp hV.pos hV.card_quotient).1
  have hfin : {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}.Finite := by
    simpa using finite_valuation_le_of_finite_quotient (x := (p : V))
  have hp1 := hV.valuation_natCast_lt_one hp
  have hp0 : 0 < V.valuation (p : K) := (Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨μ, ⟨hμp, hμ1⟩, hmax⟩ := Set.exists_max_image _ id hfin ⟨_, le_rfl, hp1⟩
  have hμ0 : 0 < μ := hp0.trans_le hμp
  refine ⟨(Units.mk0 μ hμ0.ne')⁻¹, ?_, fun γ hγ ↦ ?_,
    Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1} + 1, ?_⟩
  · rw [Left.one_lt_inv_iff, ← Units.val_lt_val]
    exact hμ1
  · rw [inv_le', ← Units.val_le_val]
    change ((γ⁻¹ : V.ValueGroupˣ) : V.ValueGroup) ≤ μ
    have h1 : ((γ⁻¹ : V.ValueGroupˣ) : V.ValueGroup) < 1 := by
      have : γ⁻¹ < 1 := Left.inv_lt_one_iff.2 hγ
      exact_mod_cast this
    rcases le_or_gt (V.valuation (p : K)) ((γ⁻¹ : V.ValueGroupˣ) : V.ValueGroup) with h | h
    · exact hmax _ ⟨h, h1⟩
    · exact h.le.trans hμp
  · have h := pow_lt_valuation_of_natCard_lt V hfin hp0.ne' (Nat.lt_succ_self _) hμ1
    rw [inv_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]
    exact (inv_le_inv₀ hp0 (pow_pos hμ0 _)).2 h.le

/-- Let `L = K(α)` with `α ^ ℓ = a ∈ K`, `ℓ` prime, and `v(a)` not in `ϖ ^ ℤ Γ ^ ℓ`. Then
`W = V + n W` if `v(n)⁻¹` is at most a power of the least value `ϖ > 1`. -/
theorem isDenseMod_of_pow_eq (hVW : W.comap (algebraMap K L) = V) {n ℓ : ℕ} (hn : (n : K) ≠ 0)
    (hℓ : ℓ.Prime) {ϖ : V.ValueGroupˣ} (hmin : ∀ γ : V.ValueGroupˣ, 1 < γ → ϖ ≤ γ) {N : ℕ}
    (hN : (V.valuation (n : K))⁻¹ ≤ ((ϖ ^ N : V.ValueGroupˣ) : V.ValueGroup))
    {a : K} {γ : V.ValueGroupˣ} (ha : V.valuation a = γ)
    (hγ : ∀ (k : ℤ) (δ : V.ValueGroupˣ), γ ≠ ϖ ^ k * δ ^ ℓ)
    {α : L} (hα : α ^ ℓ = algebraMap K L a) (hgen : Function.Surjective (aeval (R := K) α)) :
    IsDenseMod n V W := by
  have hγ' {i : ℕ} (hi : 0 < i) (hiℓ : i < ℓ) (k : ℤ) (δ : V.ValueGroupˣ) :
      γ ^ i ≠ ϖ ^ k * δ ^ ℓ := fun h ↦
    let ⟨k, δ, h⟩ := exists_eq_of_pow_eq hℓ hi hiℓ h
    hγ k δ h
  have ha0 : a ≠ 0 := by rintro rfl; exact γ.ne_zero (by rw [← ha, map_zero])
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne_zero, eq_comm, map_eq_zero] at hα
    exact ha0 hα
  have hpow (c : K) (i : ℕ) : W.valuation (algebraMap K L c * α ^ i) ^ ℓ =
      W.valuation (algebraMap K L (c ^ ℓ * a ^ i)) := by
    rw [← map_pow, mul_pow, pow_right_comm, hα, map_mul (algebraMap K L), map_pow, map_pow]
  have hval {c : K} (hc : c ≠ 0) (i : ℕ) : V.valuation (c ^ ℓ * a ^ i) =
      ((Units.mk0 (V.valuation c) ((_root_.map_ne_zero _).2 hc) ^ ℓ * γ ^ i : V.ValueGroupˣ) :
        V.ValueGroup) := by
    rw [map_mul, map_pow, map_pow, ha]
    simp
  -- the terms `c αⁱ` have distinct values
  have hdist : ∀ i j : ℕ, i < j → j < ℓ → ∀ c e : K, c ≠ 0 → e ≠ 0 →
      W.valuation (algebraMap K L c * α ^ i) ≠ W.valuation (algebraMap K L e * α ^ j) := by
    intro i j hij hj c e hc he h
    have h2 := congrArg (· ^ ℓ) h
    simp only [hpow] at h2
    rw [valuation_algebraMap_eq_iff hVW, hval hc, hval he, Units.val_inj] at h2
    set u := Units.mk0 (V.valuation c) ((_root_.map_ne_zero _).2 hc)
    set v := Units.mk0 (V.valuation e) ((_root_.map_ne_zero _).2 he)
    refine hγ' (i := j - i) (by omega) (by omega) 0 (u / v) ?_
    rw [zpow_zero, one_mul, div_pow, eq_div_iff_mul_eq']
    apply mul_right_cancel (b := γ ^ i)
    rw [h2, mul_right_comm, ← pow_add, Nat.sub_add_cancel hij.le, mul_comm]
  -- a term `c αⁱ ∈ W` with `0 < i` is divisible by `n`
  have hsmall : ∀ i : ℕ, 0 < i → i < ℓ → ∀ c : K, W.valuation (algebraMap K L c * α ^ i) ≤ 1 →
      W.valuation (algebraMap K L c * α ^ i) ≤ W.valuation (n : L) := by
    intro i hi hiℓ c h1
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    by_contra! hlt
    have h2 := pow_lt_pow_left₀ hlt zero_le hℓ.ne_zero
    have h3 := pow_le_one₀ (n := ℓ) zero_le h1
    rw [hpow, ← map_natCast (algebraMap K L), ← map_pow, ← map_pow,
      valuation_algebraMap_lt_iff hVW, hval hc] at h2
    rw [hpow, ← map_one W.valuation, ← map_one (algebraMap K L),
      valuation_algebraMap_le_iff hVW, hval hc, map_one] at h3
    set u := Units.mk0 (V.valuation c) ((_root_.map_ne_zero _).2 hc)
    have hn0 : 0 < V.valuation (n : K) := (Valuation.pos_iff _).2 hn
    have h4 : (u ^ ℓ * γ ^ i)⁻¹ ≤ ϖ ^ (N * ℓ) := by
      rw [← Units.val_le_val, Units.val_inv_eq_inv_val, pow_mul, Units.val_pow_eq_pow_val _ ℓ]
      refine le_trans ?_ (pow_le_pow_left₀ zero_le hN ℓ)
      rw [inv_pow]
      refine inv_anti₀ (pow_pos hn0 _) ?_
      rw [← map_pow]
      exact h2.le
    have h5 : 1 ≤ (u ^ ℓ * γ ^ i)⁻¹ := by
      rw [Left.one_le_inv_iff, ← Units.val_le_val]
      exact h3
    obtain ⟨k, hk⟩ := exists_eq_pow_of_le hmin _ h5 h4
    refine hγ' hi hiℓ (-k) u⁻¹ ?_
    rw [zpow_neg, zpow_natCast, ← hk, inv_inv, inv_pow, mul_right_comm, mul_inv_cancel, one_mul]
  intro z hz
  obtain ⟨P, rfl⟩ := hgen z
  have hmonic : (X ^ ℓ - C a).Monic := monic_X_pow_sub_C a hℓ.ne_zero
  have hroot : aeval α (X ^ ℓ - C a) = 0 := by simp [hα]
  set Q := P %ₘ (X ^ ℓ - C a)
  have hQ : aeval α Q = aeval α P := aeval_modByMonic_eq_self_of_root hroot
  have hdeg : Q.natDegree < ℓ := by
    have := natDegree_modByMonic_lt P hmonic (by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at this
      exact hℓ.ne_zero this)
    rwa [natDegree_X_pow_sub_C] at this
  have hsum : aeval α P = ∑ i ∈ Finset.range ℓ, algebraMap K L (Q.coeff i) * α ^ i := by
    rw [← hQ, aeval_eq_sum_range' hdeg]
    simp only [Algebra.smul_def]
  have hterm : ∀ i ∈ Finset.range ℓ,
      W.valuation (algebraMap K L (Q.coeff i) * α ^ i) ≤ 1 := by
    intro i hi
    refine le_trans ?_ ((W.valuation_le_one_iff _).2 hz)
    rw [hsum]
    refine valuation_le_valuation_sum _ (fun i ↦ algebraMap K L (Q.coeff i) * α ^ i) ?_ hi
    intro i hi j hj h0 hij
    have hci : Q.coeff i ≠ 0 := by rintro h; simp [h] at h0
    have hcj : Q.coeff j ≠ 0 := by
      intro h
      simp only [h, map_zero, zero_mul, map_eq_zero] at hij
      exact h0 (by simpa using hij)
    rw [Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hdist i j h hj _ _ hci hcj)
    · exact h
    · exact absurd hij.symm (hdist j i h hi _ _ hcj hci)
  have hnL : (n : L) ≠ 0 := by
    simpa using (_root_.map_ne_zero (algebraMap K L)).2 hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne_zero
  have h0 := hterm 0 (Finset.mem_range.2 hℓ.pos)
  rw [pow_zero, mul_one, W.valuation_le_one_iff, ← ValuationSubring.mem_comap, hVW] at h0
  refine ⟨Q.coeff 0, h0, (∑ i ∈ Finset.range m, algebraMap K L (Q.coeff (i + 1)) * α ^ (i + 1)) / n,
    ?_, ?_⟩
  · rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hnL)]
    refine Valuation.map_sum_le _ fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact hsmall _ i.succ_pos (by omega) _ (hterm _ (Finset.mem_range.2 (by omega)))
  · rw [mul_div_cancel₀ _ hnL, hsum, hm, Finset.sum_range_succ', pow_zero, mul_one, add_comm]

/-- **Prestel–Roquette, Thm. 3.1, "only if", second part.** The value group of a p-adically
closed field is a `ℤ`-group. -/
theorem IsPadicallyClosed.isPresburgerGroup {p d : ℕ} (hp : p.Prime) {K : Type} [Field K]
    {V : ValuationSubring K} (hV : IsPadicallyClosed p d V) :
    IsPresburgerGroup V.ValueGroupˣ := by
  have := hV.1.charZero
  obtain ⟨ϖ, h1, hmin, N, hN⟩ := hV.1.exists_least hp
  refine isPresburgerGroup_of_forall_prime h1 hmin fun ℓ hℓ γ ↦ ?_
  by_contra! hγ
  obtain ⟨a, ha⟩ := V.valuation_surjective γ
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) a) hℓ.pos
  let L := IntermediateField.adjoin K {β}
  let α : L := ⟨β, IntermediateField.mem_adjoin_simple_self K β⟩
  have hα : α ^ ℓ = algebraMap K L a := Subtype.ext hβ
  obtain ⟨W, hW⟩ := OAI.RingTheory.LogValuation.exists_subring_extension V (algebraMap K L)
  have hd := isDenseMod_of_pow_eq hW (Nat.cast_ne_zero.2 hp.ne_zero) hℓ hmin hN ha hγ hα
    (surjective_aeval_adjoin_simple _ (Algebra.IsAlgebraic.isAlgebraic β))
  obtain ⟨b, hb⟩ := hV.2 L W hW ((isPValuation_iff_isDenseMod hp hV.1 hW).2 hd) α
  have hba : b ^ ℓ = a := (algebraMap K L).injective (by rw [map_pow, hb, hα])
  have hb0 : V.valuation b ≠ 0 := by
    intro h
    refine γ.ne_zero ?_
    rw [← ha, ← hba, map_pow, h, zero_pow hℓ.ne_zero]
  refine hγ 0 (Units.mk0 _ hb0) (Units.ext ?_)
  rw [zpow_zero, one_mul, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hba, ha]

end SectionConjecture.Standard
