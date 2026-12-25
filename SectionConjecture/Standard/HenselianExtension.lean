import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.Standard.HenselianModelComplete
import SectionConjecture.Standard.PadicRankExtension

/-!
# Extensions of the same p-rank of a henselian field with a `ℤ`-group as value group

The implication "henselian with a `ℤ`-group as value group ⟹ p-adically closed" of
Prestel–Roquette, *Formally p-adic fields*, LNM 1050, Thm. 3.1, p. 34. Let `V` be henselian with
value group a `ℤ`-group, and let `W` extend `V` to an algebraic extension `L / K` with the same
p-rank, so that `W = V + p ^ m W` for all `m`.

* `W` is integral over `V` (`isIntegral_of_mem_of_henselian`).
* `W` has the same value group as `V` (`exists_valuation_eq`): some power `w(x) ^ n` lies in the
  value group of `V`, and the least value above `1` is the same for both.
* If `x ≠ 0` has trace `0`, write `x = c (1 + p ^ m y)` with `c ∈ K` and `y ∈ W`. Then
  `0 = [L : K] + p ^ m Tr(y)` with `Tr(y) ∈ V`, so `p ^ m` divides `[L : K]` in `V` for every `m`,
  which is absurd (`mem_range_of_henselian`). This replaces the defectlessness of finitely
  ramified henselian fields.
-/

open IsLocalRing Polynomial

namespace SectionConjecture.Standard

open FundamentalInequality

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {V : ValuationSubring K} {W : ValuationSubring L}

/-- A valuation ring lying over a henselian valuation ring `V` in an algebraic extension is
integral over `V`: the integral closure `B` of `V` is local, and `W` is its localization at a
maximal ideal. -/
theorem isIntegral_of_mem_of_henselian [Algebra.IsAlgebraic K L] [HenselianLocalRing V]
    (hVW : W.comap (algebraMap K L) = V) {x : L} (hx : x ∈ W) : IsIntegral V x := by
  obtain ⟨s, b, hs, hb, hvs, hxs⟩ := exists_mul_eq hVW hx
  have : IsLocalRing (integralClosure V L) :=
    OAI.NumberTheory.Transcendence.Hensel.local_of_domain V
  have hmax := isMaximal_closureIdeal (V := V) hVW
  have hu : IsUnit (⟨s, hs⟩ : integralClosure V L) := by
    rw [← notMem_maximalIdeal, ← eq_maximalIdeal hmax, mem_closureIdeal,
      ValuationSubring.mem_nonunits_iff, hvs]
    exact lt_irrefl _
  obtain ⟨t, ht⟩ := hu.exists_right_inv
  have ht' : s * (t : L) = 1 := congrArg Subtype.val ht
  have : x = b * t := by rw [← hxs, mul_assoc, ht', mul_one]
  rw [this]
  exact hb.mul t.2

/-- If `W = V + n W` with `n` a nonunit, and `v(r)` is the least value of `V` above `1`, then
`w(r)` is the least value of `W` above `1`. -/
theorem valuation_algebraMap_le_of_one_lt {n : ℕ} (hd : IsDenseMod n V W)
    (hVW : W.comap (algebraMap K L) = V) (hn : V.valuation (n : K) < 1) {r : K}
    (hr1 : 1 < V.valuation r) (hr : ∀ x : K, 1 < V.valuation x → V.valuation r ≤ V.valuation x)
    {t : L} (ht : 1 < W.valuation t) : W.valuation (algebraMap K L r) ≤ W.valuation t := by
  have hr0 : 0 < V.valuation r := zero_lt_one.trans hr1
  have hwr : 0 < W.valuation (algebraMap K L r) := by
    rw [← map_zero W.valuation, ← map_zero (algebraMap K L), valuation_algebraMap_lt_iff hVW,
      map_zero]
    exact hr0
  have hlt1 (x : K) : W.valuation (algebraMap K L x) < 1 ↔ V.valuation x < 1 := by
    simpa using valuation_algebraMap_lt_iff hVW x 1
  -- values of `V` below `1` are at most `v(r)⁻¹`
  have key : ∀ x : K, V.valuation x < 1 →
      W.valuation (algebraMap K L x) ≤ W.valuation (algebraMap K L r⁻¹) := by
    intro x hx1
    rw [valuation_algebraMap_le_iff hVW]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx0 : 0 < V.valuation x := (Valuation.pos_iff _).2 hx
    have h := hr x⁻¹ (by rw [map_inv₀]; exact (one_lt_inv₀ hx0).2 hx1)
    rw [map_inv₀] at h ⊢
    exact (le_inv_comm₀ hr0 hx0).1 h
  have hle : W.valuation t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ht
  obtain ⟨a, -, y, hy, hz⟩ := hd t⁻¹ ((W.valuation_le_one_iff _).1 hle.le)
  have hny : W.valuation ((n : L) * y) ≤ W.valuation (algebraMap K L n) := by
    rw [map_mul, map_natCast (algebraMap K L)]
    exact mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 hy)
  have ha : V.valuation a < 1 := by
    rw [← hlt1, show algebraMap K L a = t⁻¹ - n * y by rw [hz]; ring]
    exact W.valuation.map_sub_lt hle (hny.trans_lt ((hlt1 _).2 hn))
  have h : W.valuation t⁻¹ ≤ W.valuation (algebraMap K L r⁻¹) := by
    rw [hz]
    exact W.valuation.map_add_le (key a ha) (hny.trans (key _ hn))
  rw [map_inv₀, map_inv₀, map_inv₀] at h
  exact (inv_le_inv₀ (zero_lt_one.trans ht) hwr).1 h

/-- Some power `w(x) ^ n`, `n > 0`, of a nonzero value of an algebraic extension lies in the value
group of `V`. -/
theorem exists_valuation_pow_eq [Algebra.IsAlgebraic K L] (W : ValuationSubring L) {x : L}
    (hx : x ≠ 0) : ∃ n : ℕ, 0 < n ∧ ∃ c : K, c ≠ 0 ∧
      W.valuation x ^ n = W.valuation (algebraMap K L c) := by
  obtain ⟨f, hf0, hf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  have hterm : ∀ i ∈ f.support, algebraMap K L (f.coeff i) * x ^ i ≠ 0 := fun i hi ↦
    mul_ne_zero ((_root_.map_ne_zero _).2 (mem_support_iff.1 hi)) (pow_ne_zero _ hx)
  obtain ⟨i, hi, j, hj, hij, hne⟩ : ∃ i ∈ f.support, ∃ j ∈ f.support,
      W.valuation (algebraMap K L (f.coeff i) * x ^ i) =
        W.valuation (algebraMap K L (f.coeff j) * x ^ j) ∧ i ≠ j := by
    by_contra! h
    obtain ⟨i, hi⟩ := support_nonempty.2 hf0
    have hle := valuation_le_valuation_sum (W := W) f.support
      (fun i ↦ algebraMap K L (f.coeff i) * x ^ i) (fun i hi j hj _ hij ↦ h i hi j hj hij) hi
    have he : aeval x f = ∑ j ∈ f.support, algebraMap K L (f.coeff j) * x ^ j :=
      (aeval_def x f).trans eval₂_eq_sum
    rw [← he, hf, map_zero, le_zero_iff, map_eq_zero] at hle
    exact hterm i hi hle
  clear hterm
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm hne.symm (by omega)
  have hci := mem_support_iff.1 hi
  have hcj := mem_support_iff.1 hj
  refine ⟨j - i, by omega, f.coeff i / f.coeff j, div_ne_zero hci hcj, ?_⟩
  have hvj : W.valuation (algebraMap K L (f.coeff j)) ≠ 0 := by simpa using hcj
  have hvx : W.valuation x ^ i ≠ 0 := by simpa using fun h ↦ absurd h hx
  rw [map_div₀, map_div₀, eq_div_iff hvj]
  apply mul_right_cancel₀ hvx
  rw [map_mul, map_mul, map_pow, map_pow] at hij
  rw [hij, mul_right_comm, ← pow_add, Nat.sub_add_cancel hlt.le, mul_comm]

/-- If `V` has a `ℤ`-group as value group and `W = V + n W` for a nonunit `n`, then `V` and `W`
have the same value group. -/
theorem exists_valuation_eq [Algebra.IsAlgebraic K L] {n : ℕ} (hd : IsDenseMod n V W)
    (hVW : W.comap (algebraMap K L) = V) (hn : V.valuation (n : K) < 1)
    (hZ : IsPresburgerGroup V.ValueGroupˣ) {x : L} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ W.valuation x = W.valuation (algebraMap K L c) := by
  obtain ⟨ϖ, h1, hmin, hdiv⟩ := hZ
  obtain ⟨r, hr⟩ := V.valuation_surjective ϖ
  have hr1 : 1 < V.valuation r := by rw [hr]; exact_mod_cast h1
  have hrmin : ∀ y : K, 1 < V.valuation y → V.valuation r ≤ V.valuation y := fun y hy ↦ by
    have := hmin (Units.mk0 (V.valuation y) (zero_lt_one.trans hy).ne') (by
      rw [← Units.val_lt_val]; exact hy)
    rw [hr]
    exact_mod_cast this
  have hwr : 1 < W.valuation (algebraMap K L r) := by
    simpa using (valuation_algebraMap_lt_iff hVW 1 r).2 (by simpa using hr1)
  obtain ⟨m, hm, c, hc, hxc⟩ := exists_valuation_pow_eq (K := K) W hx
  obtain ⟨k, hk, δ, hδ⟩ := hdiv m hm (Units.mk0 (V.valuation c) ((_root_.map_ne_zero _).2 hc))
  obtain ⟨e, he⟩ := V.valuation_surjective δ
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact δ.ne_zero he.symm
  have hve : W.valuation (algebraMap K L e) ≠ 0 := by simpa using he0
  have hc' : V.valuation c = V.valuation (r ^ k * e ^ m) := by
    rw [map_mul, map_pow, map_pow, hr, he]
    exact congrArg Units.val hδ
  rw [(valuation_algebraMap_eq_iff hVW _ _).2 hc'] at hxc
  have hq : W.valuation (x / algebraMap K L e) ^ m = W.valuation (algebraMap K L r) ^ k := by
    rw [map_div₀, div_pow, hxc, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hve)
  refine ⟨e, he0, ?_⟩
  suffices h : W.valuation (x / algebraMap K L e) = 1 by
    rwa [map_div₀, div_eq_one_iff_eq hve] at h
  rcases lt_trichotomy (W.valuation (x / algebraMap K L e)) 1 with h | h | h
  · have := pow_lt_one₀ zero_le h hm.ne'
    rw [hq] at this
    exact absurd (one_le_pow₀ hwr.le) this.not_ge
  · exact h
  · have h2 := valuation_algebraMap_le_of_one_lt hd hVW hn hr1 hrmin h
    have h3 := pow_le_pow_left₀ zero_le h2 m
    rw [hq] at h3
    exact absurd (pow_lt_pow_right₀ hwr hk) h3.not_gt

/-- A finite extension of the same p-rank of a henselian p-valued field with a `ℤ`-group as value
group is trivial: an element of trace `0` is `c (1 + p ^ m y)` with `c ∈ K` and `y ∈ W`, so
`0 = [L : K] + p ^ m Tr(y)`, which fails for large `m` unless `c = 0`. -/
theorem surjective_algebraMap_of_henselian {p : ℕ} (hp : p.Prime) [CharZero K]
    [FiniteDimensional K L] [HenselianLocalRing V] (hd : IsDenseMod p V W)
    (hVW : W.comap (algebraMap K L) = V) (hpV : V.valuation (p : K) < 1)
    (hZ : IsPresburgerGroup V.ValueGroupˣ) : Function.Surjective (algebraMap K L) := by
  intro x
  set N := Module.finrank K L with hN
  have hNpos : 0 < N := Module.finrank_pos
  have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hNpos.ne'
  refine ⟨Algebra.trace K L x / N, ?_⟩
  set z := x - algebraMap K L (Algebra.trace K L x / N) with hz
  have htr : Algebra.trace K L z = 0 := by
    rw [hz, map_sub, Algebra.trace_algebraMap, ← hN, nsmul_eq_mul, mul_div_cancel₀ _ hN0, sub_self]
  by_contra hne
  have hz0 : z ≠ 0 := fun h ↦ hne (sub_eq_zero.1 h).symm
  obtain ⟨c, hc, hzc⟩ := exists_valuation_eq hd hVW hpV hZ hz0
  have hc' : algebraMap K L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have hu : W.valuation (z / algebraMap K L c) = 1 := by
    rw [map_div₀, hzc, div_self (by simpa using hc)]
  have hpW : W.valuation (p : L) < 1 := by
    simpa using (valuation_algebraMap_lt_iff hVW (p : K) 1).2 (by simpa using hpV)
  -- `N` is divisible by `p ^ (m + 1)` in `V`, for every `m`
  have key (m : ℕ) : V.valuation (N : K) ≤ V.valuation (p : K) ^ (m + 1) := by
    obtain ⟨a, ha, y, hy, hay⟩ := hd.pow (m + 1) _ ((W.valuation_le_one_iff _).1 hu.le)
    push_cast at hay
    have hpy : W.valuation ((p : L) ^ (m + 1) * y) < 1 := by
      rw [map_mul, map_pow]
      exact mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le hpW (by omega))
        ((W.valuation_le_one_iff _).2 hy)
    have ha1 : V.valuation a = 1 := by
      have : W.valuation (algebraMap K L a) = 1 := by
        rw [show algebraMap K L a = z / algebraMap K L c - p ^ (m + 1) * y by rw [hay]; ring,
          Valuation.map_sub_eq_of_lt_left _ (by rwa [hu]), hu]
      simpa using (valuation_algebraMap_eq_iff hVW a 1).1 (by simpa using this)
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha1
    have htry : IsIntegral V (Algebra.trace K L y) :=
      Algebra.isIntegral_trace (isIntegral_of_mem_of_henselian hVW hy)
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 htry
    have hb' : (b : K) = Algebra.trace K L y := hb
    have hsum : (N : K) * a = - (p ^ (m + 1) * b) := by
      have h0 : Algebra.trace K L (z / algebraMap K L c) = 0 := by
        rw [div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, map_smul, htr, smul_zero]
      rw [hay, show (p : L) ^ (m + 1) * y = (p : K) ^ (m + 1) • y by
          rw [Algebra.smul_def, map_pow, map_natCast], map_add, map_smul, Algebra.trace_algebraMap,
        nsmul_eq_mul, smul_eq_mul, ← hb'] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have h := congrArg V.valuation hsum
    rw [map_mul, ha1, mul_one, Valuation.map_neg, map_mul, map_pow] at h
    rw [h]
    exact mul_le_of_le_one_right' (V.valuation_le_one b)
  -- the largest power of `p` dividing `N`
  obtain ⟨k, n', hn', hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hNpos.ne' p hp.ne_one
  have hvp : 0 < V.valuation (p : K) := (Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hn1 : V.valuation (n' : K) = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V n')) (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn')
    have h1 : V.valuation ((u : K) * p + w * n') < 1 := by
      refine V.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
      · exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V u))).trans_lt hpV
      · exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V w))).trans_lt hlt
    rw [show (u : K) * p + w * n' = 1 by exact_mod_cast huw, map_one] at h1
    exact lt_irrefl _ h1
  have h := key k
  rw [hk, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hn1, mul_one] at h
  exact absurd (pow_lt_pow_right_of_lt_one₀ hvp hpV k.lt_succ_self) h.not_gt

/-- **Prestel–Roquette, Thm. 3.1, "if".** An algebraic extension of the same p-rank of a
henselian p-valued field with a `ℤ`-group as value group is trivial. -/
theorem surjective_algebraMap_of_henselian_of_isAlgebraic {p d : ℕ} (hp : p.Prime)
    [Algebra.IsAlgebraic K L] [HenselianLocalRing V] (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V)
    (hZ : IsPresburgerGroup V.ValueGroupˣ) : Function.Surjective (algebraMap K L) := by
  intro x
  have := hV.charZero
  let E := IntermediateField.adjoin K {x}
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hd : IsDenseMod p V (W.comap (algebraMap E L)) := by
    intro z hz
    obtain ⟨a, ha, y, hy, hay⟩ := (isPValuation_iff_isDenseMod hp hV hVW).1 hW z hz
    have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hp0 : (p : L) ≠ 0 := by
      simpa using (_root_.map_ne_zero (algebraMap K L)).2 hpK
    have hpE : (p : E) ≠ 0 := by
      simpa using (_root_.map_ne_zero (algebraMap K E)).2 hpK
    have hy' : algebraMap E L ((z - algebraMap K E a) / p) = y := by
      rw [map_div₀, map_sub, map_natCast, ← IsScalarTower.algebraMap_apply K E L,
        div_eq_iff hp0, mul_comm, sub_eq_iff_eq_add']
      exact hay
    refine ⟨a, ha, (z - algebraMap K E a) / p, ?_, ?_⟩
    · rw [ValuationSubring.mem_comap, hy']
      exact hy
    · rw [mul_div_cancel₀ _ hpE]
      ring
  obtain ⟨c, hc⟩ := surjective_algebraMap_of_henselian hp hd
    (by rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hVW])
    (hV.valuation_natCast_lt_one hp) hZ ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  exact ⟨c, congrArg Subtype.val hc⟩

end SectionConjecture.Standard
