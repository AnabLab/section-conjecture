import Mathlib

/-!
# Galois extensions in which almost every prime splits completely

Let `L/K` be a finite Galois extension of number fields in which every prime of `𝓞 L` not
containing `2` has trivial decomposition group. Then `L = K`
(`SectionConjecture.NumberField.finrank_eq_one_of_stabilizer_trivial`). This is the special case
of the Chebotarev density theorem needed in Part I; we prove it by counting ideals.

Let `T` be the primes of `K` over `2`. The number of nonzero ideals of `𝓞 K` of norm at most `x`
prime to `T` is asymptotic to `c x` with `c > 0` (`exists_tendsto_ncard_coprimeIdeals`, by
induction on `T` from `NumberField.Ideal.tendsto_norm_le_div_atTop`); hence `∑ 1 / N I` over
these ideals diverges (`not_bddAbove_sum_inv_absNorm`). If `[L : K] > 1`, choose for every prime
`p ∉ T` a prime `P` of `𝓞 L` above it and some `σ ≠ 1` in `Gal(L/K)`. The primes `P` and `σ P`
have norm `N p`, and they are distinct and lie over `p` only. Sending `(I, J)` to the ideal of
`𝓞 L` obtained by replacing each prime `p` of `I` by `P` and each prime `p` of `J` by `σ P` is
injective and multiplies norms. So `𝓞 L` has at least `∑_{N I ≤ y} c x / N I` ideals of norm
at most `x`, for every `y` and `x` large, against the linear bound for `L` (`false_of_lifts`).

## References

* J. Neukirch, *Algebraic Number Theory*, Ch. VII, §13 (Cor. 13.10 for the statement).
-/

open Filter Ideal Topology UniqueFactorizationMonoid
open scoped NumberField Pointwise

namespace SectionConjecture.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- A nonzero ideal has nonzero norm. -/
theorem absNorm_ne_zero_of_ne_bot {M : Type*} [Field M] [NumberField M] {I : Ideal (𝓞 M)}
    (h : I ≠ ⊥) : absNorm I ≠ 0 :=
  fun h' => h (absNorm_eq_zero_iff.mp h')

/-- The nonzero ideals of `𝓞 K` of norm at most `x` that are contained in no prime of `T`. -/
def coprimeIdeals (T : Finset (Ideal (𝓞 K))) (x : ℝ) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ ⊥ ∧ (absNorm I : ℝ) ≤ x ∧ ∀ p ∈ T, ¬ I ≤ p}

/-- There are finitely many ideals of bounded norm. -/
theorem coprimeIdeals_finite (T : Finset (Ideal (𝓞 K))) (x : ℝ) :
    (coprimeIdeals T x).Finite :=
  (finite_setOfPred_absNorm_le ⌊x⌋₊).subset fun I hI => by
    simp only [Set.mem_ofPred_eq]
    exact Nat.le_floor hI.2.1

/-- Without conditions, `coprimeIdeals` is the set of nonzero ideals of norm at most `x`. -/
theorem coprimeIdeals_empty (x : ℝ) :
    coprimeIdeals (∅ : Finset (Ideal (𝓞 K))) x = {I | (absNorm I : ℝ) ≤ x} \ {⊥} := by
  ext I
  simp [coprimeIdeals, and_comm]

/-- Removing one more prime `q`: the ideals prime to `T` and divisible by `q` are `q J` with `J`
prime to `T` of norm at most `x / N q`. -/
theorem ncard_coprimeIdeals_insert {T : Finset (Ideal (𝓞 K))} (hT : ∀ p ∈ T, p.IsPrime)
    {q : Ideal (𝓞 K)} [hq : q.IsMaximal] (hq0 : q ≠ ⊥) (hqT : q ∉ T) (x : ℝ) :
    (coprimeIdeals (insert q T) x).ncard + (coprimeIdeals T (x / absNorm q)).ncard =
      (coprimeIdeals T x).ncard := by
  have hN : (0 : ℝ) < absNorm q := by
    exact_mod_cast Nat.pos_of_ne_zero (absNorm_ne_zero_of_ne_bot hq0)
  have h1 : coprimeIdeals (insert q T) x = coprimeIdeals T x \ {I | I ≤ q} := by
    ext I
    simp only [coprimeIdeals, Finset.mem_insert, forall_eq_or_imp, Set.mem_sdiff,
      Set.mem_ofPred_eq]
    tauto
  have h2 : coprimeIdeals T x ∩ {I | I ≤ q} = (q * ·) '' coprimeIdeals T (x / absNorm q) := by
    ext I
    simp only [coprimeIdeals, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨hI0, hIx, hIT⟩, hIq⟩
      obtain ⟨J, rfl⟩ := (dvd_iff_le).mpr hIq
      refine ⟨J, ⟨right_ne_zero_of_mul hI0, ?_, fun p hp hJp => hIT p hp
        (le_trans Ideal.mul_le_right hJp)⟩, rfl⟩
      rw [le_div_iff₀ hN, mul_comm]
      simpa [map_mul] using hIx
    · rintro ⟨J, ⟨hJ0, hJx, hJT⟩, rfl⟩
      refine ⟨⟨mul_ne_zero hq0 hJ0, ?_, fun p hp hqJ => ?_⟩, Ideal.mul_le_left⟩
      · rw [le_div_iff₀ hN, mul_comm] at hJx
        simpa [map_mul] using hJx
      · rcases ((hT p hp).mul_le).mp hqJ with h | h
        · have := hq.eq_of_le (hT p hp).ne_top h
          exact hqT (this ▸ hp)
        · exact hJT p hp h
  rw [h1, ← Set.ncard_inter_add_ncard_sdiff_eq_ncard (coprimeIdeals T x) {I | I ≤ q}
    (coprimeIdeals_finite T x), h2, Set.ncard_image_of_injective _
    (fun J₁ J₂ h => mul_left_cancel₀ hq0 h), add_comm]

/-- **Ideals coprime to finitely many primes.** The number of nonzero ideals of `𝓞 K` of norm at
most `x` that are coprime to the primes in `T` grows linearly in `x`. -/
theorem exists_tendsto_ncard_coprimeIdeals (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsPrime ∧ p ≠ ⊥) :
    ∃ c > 0, Tendsto (fun x : ℝ => ((coprimeIdeals T x).ncard : ℝ) / x) atTop (𝓝 c) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨_, NumberField.dedekindZeta_residue_pos K, ?_⟩
    rw [NumberField.dedekindZeta_residue_def]
    have h := (NumberField.Ideal.tendsto_norm_le_div_atTop K).sub tendsto_inv_atTop_zero
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [coprimeIdeals_empty, Set.ncard_sdiff_singleton_of_mem
      (s := {I : Ideal (𝓞 K) | (absNorm I : ℝ) ≤ x}) (a := ⊥) (by simp [hx.le]),
      ← Nat.card_coe_set_eq]
    have h1 : 1 ≤ Nat.card {I : Ideal (𝓞 K) | (absNorm I : ℝ) ≤ x} := by
      have : Finite {I : Ideal (𝓞 K) | (absNorm I : ℝ) ≤ x} :=
        ((finite_setOfPred_absNorm_le ⌊x⌋₊).subset fun I hI => Nat.le_floor hI).to_subtype
      exact Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨⟨⊥, by simp [hx.le]⟩⟩, this⟩)
    rw [Nat.cast_sub h1, sub_div, Nat.cast_one, one_div]
    rfl
  | insert q T hqT ih =>
    obtain ⟨c, hc, hlim⟩ := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
    obtain ⟨hqP, hq0⟩ := hT q (Finset.mem_insert_self q T)
    have : q.IsMaximal := hqP.isMaximal hq0
    set N : ℝ := (absNorm q : ℝ)
    have hN1 : 1 < N := by
      have h0 := absNorm_ne_zero_of_ne_bot hq0
      have h1 : absNorm q ≠ 1 := fun h => hqP.ne_top (absNorm_eq_one_iff.mp h)
      simp only [N]
      exact_mod_cast (by omega : 1 < absNorm q)
    have hN : 0 < N := one_pos.trans hN1
    refine ⟨c * (1 - 1 / N), mul_pos hc (by
      rw [sub_pos, div_lt_one hN]; exact hN1), ?_⟩
    have hdiv := (hlim.comp (tendsto_id.atTop_div_const hN)).div_const N
    have := hlim.sub hdiv
    rw [show c * (1 - 1 / N) = c - c / N by ring]
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h := ncard_coprimeIdeals_insert (fun p hp => (hT p (Finset.mem_insert_of_mem hp)).1)
      hq0 hqT x
    simp only [Function.comp_apply, id]
    rw [← h, Nat.cast_add]
    field_simp
    ring

/-- `coprimeIdeals T x` is monotone in `x`. -/
theorem coprimeIdeals_mono (T : Finset (Ideal (𝓞 K))) {x y : ℝ} (h : x ≤ y) :
    coprimeIdeals T x ⊆ coprimeIdeals T y :=
  fun _ hI => ⟨hI.1, hI.2.1.trans h, hI.2.2⟩

/-- The divergence of `∑ 1 / N I` over the ideals coprime to `T`: the partial sums over ideals of
norm at most `y` are unbounded. -/
theorem not_bddAbove_sum_inv_absNorm (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsPrime ∧ p ≠ ⊥) (B : ℝ) : ∃ y : ℝ,
      B < ∑ I ∈ (coprimeIdeals_finite T y).toFinset, (1 : ℝ) / absNorm I := by
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_ncard_coprimeIdeals T hT
  set A : ℝ → ℝ := fun x => (coprimeIdeals T x).ncard
  set G : ℝ → ℝ := fun y => ∑ I ∈ (coprimeIdeals_finite T y).toFinset, (1 : ℝ) / absNorm I
  -- the increments over dyadic blocks
  have hinc : ∀ y, 0 < y → (A (2 * y) - A y) / (2 * y) ≤ G (2 * y) - G y := by
    intro y hy
    have hsub : (coprimeIdeals_finite T y).toFinset ⊆ (coprimeIdeals_finite T (2 * y)).toFinset :=
      Set.Finite.toFinset_subset_toFinset.mpr (coprimeIdeals_mono T (by linarith))
    simp only [G, A]
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, Set.ncard_eq_toFinset_card _
      (coprimeIdeals_finite T _), Set.ncard_eq_toFinset_card _ (coprimeIdeals_finite T _),
      ← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub,
      div_eq_mul_one_div, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun I hI => ?_
    obtain ⟨hI, -⟩ := Finset.mem_sdiff.mp hI
    have hI := (Set.Finite.mem_toFinset _).mp hI
    have hpos : (0 : ℝ) < absNorm I := by
      exact_mod_cast Nat.pos_of_ne_zero (absNorm_ne_zero_of_ne_bot hI.1)
    exact one_div_le_one_div_of_le hpos hI.2.1
  have hlim2 : Tendsto (fun y => (A (2 * y) - A y) / (2 * y)) atTop (𝓝 (c - c / 2)) := by
    have h1 := hlim.comp (tendsto_id.const_mul_atTop' two_pos)
    have h2 := hlim.div_const 2
    refine (h1.sub h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply, id, A]
    field_simp
  obtain ⟨Y, hY⟩ := eventually_atTop.mp <| (hlim2.eventually (lt_mem_nhds (by linarith :
    c / 4 < c - c / 2))).and (eventually_gt_atTop 0)
  have hG0 : ∀ y, 0 ≤ G y := fun y => Finset.sum_nonneg fun _ _ => by positivity
  have hgrow : ∀ m : ℕ, m * (c / 4) ≤ G (2 ^ m * Y) := by
    intro m
    induction m with
    | zero => simpa using hG0 _
    | succ m ih =>
      have hy : Y ≤ 2 ^ m * Y := le_mul_of_one_le_left (hY Y le_rfl).2.le (one_le_pow₀ one_le_two)
      have h := hinc _ (hY _ hy).2
      have h' := (hY _ hy).1.le
      rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc]
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (B / (c / 4))
  refine ⟨2 ^ m * Y, lt_of_lt_of_le ?_ (hgrow m)⟩
  rwa [div_lt_iff₀ (by positivity)] at hm

variable {L : Type*} [Field L] [NumberField L]

/-- The prime factors of an ideal prime to `T` are nonzero primes outside `T`. -/
theorem isPrime_of_mem_normalizedFactors {T : Finset (Ideal (𝓞 K))} {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) (hIT : ∀ p ∈ T, ¬ I ≤ p) {p : Ideal (𝓞 K)} (hp : p ∈ normalizedFactors I) :
    p.IsPrime ∧ p ≠ ⊥ ∧ p ∉ T := by
  rw [Ideal.mem_normalizedFactors_iff hI] at hp
  exact ⟨hp.1, fun h => hI (le_bot_iff.mp (h ▸ hp.2)), fun h => hIT p h hp.2⟩

section Lift

variable {T : Finset (Ideal (𝓞 K))} (P : Bool → Ideal (𝓞 K) → Ideal (𝓞 L))

/-- The factors of `I` tagged `false` and those of `J` tagged `true`. -/
private noncomputable def tagged (I J : Ideal (𝓞 K)) : Multiset (Bool × Ideal (𝓞 K)) :=
  (normalizedFactors I).map (Prod.mk false) + (normalizedFactors J).map (Prod.mk true)

/-- Replace the factors of `I` by their `P false`-images and those of `J` by `P true`. -/
private noncomputable def lift (I J : Ideal (𝓞 K)) : Ideal (𝓞 L) :=
  ((tagged I J).map fun x => P x.1 x.2).prod

private theorem good_of_mem_tagged {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ ∀ p ∈ T, ¬ I ≤ p)
    (hJ : J ≠ ⊥ ∧ ∀ p ∈ T, ¬ J ≤ p) {x : Bool × Ideal (𝓞 K)} (hx : x ∈ tagged I J) :
    x.2.IsPrime ∧ x.2 ≠ ⊥ ∧ x.2 ∉ T := by
  rcases Multiset.mem_add.mp hx with hx | hx <;> obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  · exact isPrime_of_mem_normalizedFactors hI.1 hI.2 hp
  · exact isPrime_of_mem_normalizedFactors hJ.1 hJ.2 hp

private theorem filter_tagged (I J : Ideal (𝓞 K)) (b : Bool) :
    ((tagged I J).filter (·.1 = b)).map Prod.snd =
      normalizedFactors (if b then J else I) := by
  cases b <;> simp [tagged, Multiset.filter_add, Multiset.filter_map, Multiset.map_map]

/-- A nonzero ideal is the product of its prime factors. -/
theorem prod_normalizedFactors_ideal {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (normalizedFactors I).prod = I := by
  rw [prod_normalizedFactors_eq hI, normalize_eq]

variable {P}
variable (hprime : ∀ b p, p.IsPrime → p ≠ ⊥ → p ∉ T → (P b p).IsPrime)
  (hnorm : ∀ b p, p.IsPrime → p ≠ ⊥ → p ∉ T → absNorm (P b p) = absNorm p)
  (hinj : ∀ b c p q, p.IsPrime → p ≠ ⊥ → p ∉ T → q.IsPrime → q ≠ ⊥ → q ∉ T →
    P b p = P c q → b = c ∧ p = q)

include hprime hnorm in
private theorem normalizedFactors_lift {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ ∀ p ∈ T, ¬ I ≤ p)
    (hJ : J ≠ ⊥ ∧ ∀ p ∈ T, ¬ J ≤ p) :
    normalizedFactors (lift P I J) = (tagged I J).map fun x => P x.1 x.2 := by
  refine normalizedFactors_prod_of_prime fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨h1, h2, h3⟩ := good_of_mem_tagged hI hJ hx
  refine Ideal.prime_of_isPrime (fun h => h2 ?_) (hprime _ _ h1 h2 h3)
  rw [← absNorm_eq_zero_iff, ← hnorm x.1 x.2 h1 h2 h3, h, absNorm_bot]

include hnorm in
private theorem absNorm_lift {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ ∀ p ∈ T, ¬ I ≤ p)
    (hJ : J ≠ ⊥ ∧ ∀ p ∈ T, ¬ J ≤ p) :
    absNorm (lift P I J) = absNorm I * absNorm J := by
  rw [lift, map_multiset_prod, Multiset.map_map,
    Multiset.map_congr rfl fun x hx => by
      obtain ⟨h1, h2, h3⟩ := good_of_mem_tagged hI hJ hx
      exact hnorm x.1 x.2 h1 h2 h3]
  conv_rhs => rw [← prod_normalizedFactors_ideal hI.1, ← prod_normalizedFactors_ideal hJ.1]
  simp [tagged, Multiset.map_map, map_multiset_prod]

include hprime hnorm hinj in
private theorem lift_inj {I J I' J' : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ ∀ p ∈ T, ¬ I ≤ p)
    (hJ : J ≠ ⊥ ∧ ∀ p ∈ T, ¬ J ≤ p) (hI' : I' ≠ ⊥ ∧ ∀ p ∈ T, ¬ I' ≤ p)
    (hJ' : J' ≠ ⊥ ∧ ∀ p ∈ T, ¬ J' ≤ p) (h : lift P I J = lift P I' J') : I = I' ∧ J = J' := by
  classical
  set G : Set (Bool × Ideal (𝓞 K)) := {x | x.2.IsPrime ∧ x.2 ≠ ⊥ ∧ x.2 ∉ T}
  set F : Bool × Ideal (𝓞 K) → Ideal (𝓞 L) := fun x => P x.1 x.2
  have hF : Set.InjOn F G := fun x hx y hy hxy => by
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2 hxy
    exact Prod.ext h1 h2
  have hback : ∀ {I J}, (I ≠ ⊥ ∧ ∀ p ∈ T, ¬ I ≤ p) → (J ≠ ⊥ ∧ ∀ p ∈ T, ¬ J ≤ p) →
      (normalizedFactors (lift P I J)).map (Function.invFunOn F G) = tagged I J := by
    intro I J hI hJ
    rw [normalizedFactors_lift hprime hnorm hI hJ, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (tagged I J)]
    exact Multiset.map_congr rfl fun x hx => hF.leftInvOn_invFunOn (good_of_mem_tagged hI hJ hx)
  have ht : tagged I J = tagged I' J' := by rw [← hback hI hJ, ← hback hI' hJ', h]
  have hfI := filter_tagged I J false
  have hfJ := filter_tagged I J true
  rw [ht, filter_tagged] at hfI hfJ
  simp only [Bool.false_eq_true, ↓reduceIte] at hfI hfJ
  refine ⟨?_, ?_⟩
  · rw [← prod_normalizedFactors_ideal hI.1, ← prod_normalizedFactors_ideal hI'.1, hfI]
  · rw [← prod_normalizedFactors_ideal hJ.1, ← prod_normalizedFactors_ideal hJ'.1, hfJ]

include hprime hnorm hinj in
private theorem sum_ncard_le (F₀ : Finset (Ideal (𝓞 K)))
    (hF₀ : ∀ I ∈ F₀, I ≠ ⊥ ∧ ∀ p ∈ T, ¬ I ≤ p) (x : ℝ) :
    ∑ I ∈ F₀, (coprimeIdeals T (x / absNorm I)).ncard ≤
      Nat.card {J : Ideal (𝓞 L) // (absNorm J : ℝ) ≤ x} := by
  classical
  have hfin : {J : Ideal (𝓞 L) | (absNorm J : ℝ) ≤ x}.Finite :=
    (finite_setOfPred_absNorm_le ⌊x⌋₊).subset fun J hJ => Nat.le_floor hJ
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  simp_rw [Set.ncard_eq_toFinset_card _ (coprimeIdeals_finite T _)]
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun y => lift P y.1 y.2) (fun y hy => ?_) ?_
  · obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
    have hJ := (Set.Finite.mem_toFinset _).mp hy2
    have hI := hF₀ _ hy1
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [absNorm_lift hnorm hI ⟨hJ.1, hJ.2.2⟩, Nat.cast_mul, mul_comm]
    have hpos : (0 : ℝ) < absNorm y.1 := by
      exact_mod_cast Nat.pos_of_ne_zero (absNorm_ne_zero_of_ne_bot hI.1)
    exact (le_div_iff₀ hpos).mp hJ.2.1
  · intro y hy z hz hyz
    obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hz1, hz2⟩ := Finset.mem_sigma.mp hz
    have hJy := (Set.Finite.mem_toFinset _).mp hy2
    have hJz := (Set.Finite.mem_toFinset _).mp hz2
    obtain ⟨h1, h2⟩ := lift_inj hprime hnorm hinj (hF₀ _ hy1) ⟨hJy.1, hJy.2.2⟩ (hF₀ _ hz1)
      ⟨hJz.1, hJz.2.2⟩ hyz
    exact Sigma.ext h1 (heq_of_eq h2)

include hprime hnorm hinj in
/-- **No two disjoint norm-preserving copies of the primes.** Let `T` be a finite set of
nonzero primes of `𝓞 K`. There are no two injective maps, with disjoint images, from the
nonzero primes of `𝓞 K` outside `T` to the primes of `𝓞 L` preserving the absolute norm. Such
maps would give `𝓞 L` more ideals of norm at most `x` than the linear bound
`NumberField.Ideal.tendsto_norm_le_div_atTop` allows. -/
theorem false_of_lifts (hT : ∀ p ∈ T, p.IsPrime ∧ p ≠ ⊥) : False := by
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_ncard_coprimeIdeals T hT
  have hL := NumberField.Ideal.tendsto_norm_le_div_atTop L
  set cL := (2 ^ NumberField.InfinitePlace.nrRealPlaces L *
    (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces L * NumberField.Units.regulator L *
    NumberField.classNumber L) / (NumberField.Units.torsionOrder L *
    Real.sqrt |NumberField.discr L|)
  have hbound : ∀ F₀ : Finset (Ideal (𝓞 K)), (∀ I ∈ F₀, I ≠ ⊥ ∧ ∀ p ∈ T, ¬ I ≤ p) →
      ∑ I ∈ F₀, c / absNorm I ≤ cL := by
    intro F₀ hF₀
    have hpos : ∀ I ∈ F₀, (0 : ℝ) < absNorm I := fun I hI => by
      exact_mod_cast Nat.pos_of_ne_zero (absNorm_ne_zero_of_ne_bot (hF₀ I hI).1)
    have hlhs : Tendsto (fun x : ℝ => (∑ I ∈ F₀, ((coprimeIdeals T (x / absNorm I)).ncard : ℝ))
        / x) atTop (𝓝 (∑ I ∈ F₀, c / absNorm I)) := by
      refine (tendsto_finsetSum _ fun I hI => (hlim.comp (tendsto_id.atTop_div_const
        (hpos I hI))).div_const (absNorm I : ℝ)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Finset.sum_div, Function.comp_apply, id]
      refine Finset.sum_congr rfl fun I hI => ?_
      have := hpos I hI
      field_simp
    refine le_of_tendsto_of_tendsto hlhs hL ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    refine div_le_div_of_nonneg_right ?_ hx.le
    exact_mod_cast sum_ncard_le hprime hnorm hinj F₀ hF₀ x
  obtain ⟨y, hy⟩ := not_bddAbove_sum_inv_absNorm T hT (cL / c)
  have h := hbound (coprimeIdeals_finite T y).toFinset fun I hI => by
    have hI := (Set.Finite.mem_toFinset _).mp hI
    exact ⟨hI.1, hI.2.2⟩
  have h' : c * ∑ I ∈ (coprimeIdeals_finite T y).toFinset, (1 : ℝ) / absNorm I ≤ cL := by
    rw [Finset.mul_sum]
    simpa only [mul_one_div] using h
  rw [div_lt_iff₀ hc, mul_comm] at hy
  linarith

end Lift

section Galois

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [IsGalois K L] in
/-- A prime with trivial decomposition group has residue degree one. -/
theorem absNorm_eq_of_stabilizer_trivial [IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L)]
    {p : Ideal (𝓞 K)} [p.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver p]
    (hQ : ∀ σ : Gal(L/K), σ • Q = Q → σ = 1) : absNorm Q = absNorm p := by
  have h1 : Nat.card (MulAction.stabilizer Gal(L/K) Q) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((hQ a a.2).trans (hQ b b.2).symm)⟩, ⟨1⟩⟩
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank p Q] at h1
  rw [← absNorm_pow_inertiaDeg p Q, Nat.eq_one_of_mul_eq_one_left h1, pow_one]

/-- **A Galois extension split at the odd primes is trivial.** If every prime of `𝓞 L` not
containing `2` has trivial decomposition group in `Gal(L/K)`, then `L = K`. -/
theorem finrank_eq_one_of_stabilizer_trivial
    (h : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q ≠ ⊥ → (2 : 𝓞 L) ∉ Q →
      ∀ σ : Gal(L/K), σ • Q = Q → σ = 1) :
    Module.finrank K L = 1 := by
  classical
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  by_contra hn
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(L/K), σ ≠ 1 := by
    by_contra! h1
    refine hn ?_
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => (h1 a).trans (h1 b).symm⟩, ⟨1⟩⟩
  set T := (normalizedFactors (Ideal.span {(2 : 𝓞 K)})).toFinset
  have h2 : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact two_ne_zero
  have hT : ∀ p ∈ T, p.IsPrime ∧ p ≠ ⊥ := fun p hp => by
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff h2] at hp
    exact ⟨hp.1, fun h => h2 (le_bot_iff.mp (h ▸ hp.2))⟩
  have h2T : ∀ p : Ideal (𝓞 K), p.IsPrime → p ∉ T → (2 : 𝓞 K) ∉ p := fun p hp hpT h2p => by
    refine hpT (Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff h2).mpr ⟨hp, ?_⟩))
    rwa [Ideal.span_singleton_le_iff_mem]
  have hex : ∀ p : Ideal (𝓞 K), p.IsPrime → ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver p :=
    fun p hp => ⟨_, (Classical.choice (Ideal.nonempty_primesOver (S := 𝓞 L) p)).2⟩
  choose! Q hQ using hex
  -- every prime above an odd prime has trivial stabilizer
  have hstab : ∀ p : Ideal (𝓞 K), p.IsPrime → p ≠ ⊥ → p ∉ T → ∀ Q' : Ideal (𝓞 L),
      Q'.IsPrime → Q'.LiesOver p → ∀ τ : Gal(L/K), τ • Q' = Q' → τ = 1 := by
    intro p hp hp0 hpT Q' hQ' hQ'p
    refine h Q' hQ' (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q') fun h2Q => h2T p hp hpT ?_
    rw [Ideal.over_def Q' p, Ideal.under_def, Ideal.mem_comap, map_ofNat]
    exact h2Q
  refine false_of_lifts (T := T) (P := fun b p => if b then σ • Q p else Q p)
    (fun b p hp hp0 hpT => ?_) (fun b p hp hp0 hpT => ?_)
    (fun b c p q hp hp0 hpT hq hq0 hqT hpq => ?_) hT
  · have := (hQ p hp).1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  · have := (hQ p hp).1
    have := (hQ p hp).2
    have := hp.isMaximal hp0
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact absNorm_eq_of_stabilizer_trivial _ (hstab p hp hp0 hpT _ inferInstance inferInstance)
  · have := (hQ p hp).2
    have := (hQ q hq).2
    have hunder : ∀ (b : Bool) (r : Ideal (𝓞 K)), r.IsPrime →
        ((if b then σ • Q r else Q r) : Ideal (𝓞 L)).under (𝓞 K) = r := by
      intro b r hr
      have := (hQ r hr).2
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact (Ideal.over_def _ r).symm
    have hpq' : p = q := by rw [← hunder b p hp, hpq, hunder c q hq]
    subst hpq'
    refine ⟨?_, rfl⟩
    have hfix : σ • Q p = Q p → False := fun he =>
      hσ (hstab p hp hp0 hpT _ (hQ p hp).1 (hQ p hp).2 σ he)
    cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpq
    · rfl
    · exact (hfix hpq.symm).elim
    · exact (hfix hpq).elim
    · rfl

end Galois

end SectionConjecture.NumberField
