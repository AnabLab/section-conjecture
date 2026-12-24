import SectionConjecture.LogBound.MovingGates.Substitute

/-!
# Evaluation after the substitution

Evaluation commutes with the substitution of #1442 (`Subst.run`) under absolute convergence of
the majorant; used for the p-adic matching.

For `s : Subst J J' K`, `σ : K →+* W` into a complete normed field and a point `z : J' → W`,
`subPt s σ z` is the point `j ↦ eval σ z (U j)` (moved), `j ↦ z (ι j)` (kept), and `majPt s σ z`
is its majorant `j ↦ ∑' a, ‖term σ z (U j) a‖` (moved), `j ↦ ‖z (ι j)‖` (kept).

* `termNorm σ z g`: the `ℓ¹`-norm of the terms of `g` at `z`; it is submultiplicative
  (`termNorm_mul_le`).
* `absolute_eval_term`: the `i`-th term of the substitution converges absolutely, evaluates to the
  `i`-th term of `f` at `subPt s σ z`, and has `termNorm` at most `‖σ (f.coeff i)‖` times the
  monomial `i` at `majPt s σ z`.
* `eval_run`: if the majorant series converges, `run f` converges absolutely at `z` and its value
  is the value of `f` at `subPt s σ z`; `absolute_subPt`: `f` converges absolutely there.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.Specialize

open OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
open SectionConjecture.LogBound.MovingGates
open HahnSeries

section TermNorm

variable {L K W : Type*} [Fintype L] [Field K] [NormedField W] {σ : K →+* W} {z : L → W}

/-- The `ℓ¹`-norm of the terms of `g` at `z`. -/
def termNorm (σ : K →+* W) (z : L → W) (g : Puiseux L K) : ℝ := ∑' a, ‖term σ z g a‖

/-- `termNorm` is nonnegative. -/
theorem termNorm_nonneg (g : Puiseux L K) : 0 ≤ termNorm σ z g :=
  tsum_nonneg fun _ => norm_nonneg _

/-- The norm of a monomial is the monomial at the norms. -/
theorem norm_mon_eq_mon_norm (z : L → W) (c : L → ℤ) : ‖mon z c‖ = mon (fun x => ‖z x‖) c := by
  simp only [mon, norm_prod, norm_zpow]

/-- `termNorm` of a monomial. -/
theorem termNorm_single (c : L → ℤ) (x : K) :
    termNorm σ z (single c x) = ‖σ x‖ * ‖mon z c‖ := by
  rw [termNorm, tsum_eq_single c]
  · rw [term, coeff_single_same, norm_mul]
  · intro a ha
    rw [term, coeff_single_of_ne ha, map_zero, zero_mul, norm_zero]

/-- `termNorm` of `1`. -/
theorem termNorm_one : termNorm σ z (1 : Puiseux L K) = 1 := by
  rw [← single_zero_one, termNorm_single, map_one, norm_one, mon_zero, norm_one, one_mul]

/-- `termNorm` is submultiplicative on absolutely convergent series. -/
theorem termNorm_mul_le {f g : Puiseux L K} (hf : Absolute σ z f) (hg : Absolute σ z g) :
    termNorm σ z (f * g) ≤ termNorm σ z f * termNorm σ z g := by
  have H := (splitPair (G := L → ℤ)).summable_iff.mpr (hf.summable.mul_norm hg.summable)
  have hle : ∀ a, ‖term σ z (f * g) a‖ ≤ ∑' i, ‖term σ z f i * term σ z g (a - i)‖ :=
    fun a => (hf.term_mul hg a).norm_le_of_bounded (H.prod_factor a).hasSum fun _ => le_rfl
  have hfg : Summable fun y : (L → ℤ) × (L → ℤ) => ‖term σ z f y.1‖ * ‖term σ z g y.2‖ :=
    hf.summable.mul_of_nonneg hg.summable (fun _ => norm_nonneg _) fun _ => norm_nonneg _
  calc termNorm σ z (f * g)
      ≤ ∑' a, ∑' i, ‖term σ z f i * term σ z g (a - i)‖ :=
        Summable.tsum_le_tsum hle (hf.mul hg).summable H.prod
    _ = ∑' x, ‖term σ z f (splitPair x).1 * term σ z g (splitPair x).2‖ :=
        (H.tsum_prod' H.prod_factor).symm
    _ = ∑' y : (L → ℤ) × (L → ℤ), ‖term σ z f y.1 * term σ z g y.2‖ :=
        splitPair.tsum_eq fun y : (L → ℤ) × (L → ℤ) => ‖term σ z f y.1 * term σ z g y.2‖
    _ = ∑' y : (L → ℤ) × (L → ℤ), ‖term σ z f y.1‖ * ‖term σ z g y.2‖ := by
        simp only [norm_mul]
    _ = termNorm σ z f * termNorm σ z g := (hf.summable.tsum_mul_tsum hg.summable hfg).symm

variable [CompleteSpace W]

/-- Powers: absolute convergence, value and `termNorm` bound. -/
theorem absolute_eval_pow {g : Puiseux L K} (hg : Absolute σ z g) (n : ℕ) :
    Absolute σ z (g ^ n) ∧ eval σ z (g ^ n) = eval σ z g ^ n ∧
      termNorm σ z (g ^ n) ≤ termNorm σ z g ^ n := by
  induction n with
  | zero => simp [termNorm_one]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ, pow_succ, pow_succ]
    exact ⟨h1.mul hg, by rw [eval_mul h1 hg, h2],
      (termNorm_mul_le h1 hg).trans (mul_le_mul_of_nonneg_right h3 (termNorm_nonneg g))⟩

/-- Finite products of powers: absolute convergence, value and `termNorm` bound. -/
theorem absolute_eval_prod_pow {ι : Type*} (t : Finset ι) (F : ι → Puiseux L K) (n : ι → ℕ)
    (hF : ∀ k ∈ t, Absolute σ z (F k)) :
    Absolute σ z (∏ k ∈ t, F k ^ n k) ∧
      eval σ z (∏ k ∈ t, F k ^ n k) = ∏ k ∈ t, eval σ z (F k) ^ n k ∧
      termNorm σ z (∏ k ∈ t, F k ^ n k) ≤ ∏ k ∈ t, termNorm σ z (F k) ^ n k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [termNorm_one]
  | @insert a t ha ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun k hk => hF k (Finset.mem_insert_of_mem hk)
    obtain ⟨p1, p2, p3⟩ := absolute_eval_pow (hF a (Finset.mem_insert_self a t)) (n a)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨p1.mul h1, by rw [eval_mul p1 h1, p2, h2],
      (termNorm_mul_le p1 h1).trans (mul_le_mul p3 h3 (termNorm_nonneg _)
        (pow_nonneg (termNorm_nonneg _) _))⟩

end TermNorm

section Point

variable {J J' K : Type} {W : Type*} [Field K] [NormedField W] [DecidableEq J] [Fintype J']

/-- The substituted point: the value of `U j` at `z` (moved `j`), and `z (ι j)` (kept `j`). -/
def subPt (s : Subst J J' K) (σ : K →+* W) (z : J' → W) : J → W :=
  fun j => if j ∈ s.moved then eval σ z (s.U j) else z (s.ι j)

/-- The majorant point: the `ℓ¹`-norm of the terms of `U j` at `z` (moved `j`), and `‖z (ι j)‖`
(kept `j`). -/
def majPt (s : Subst J J' K) (σ : K →+* W) (z : J' → W) : J → ℝ :=
  fun j => if j ∈ s.moved then ∑' a, ‖term σ z (s.U j) a‖ else ‖z (s.ι j)‖

end Point

section Run

variable {J J' K : Type} {W : Type*} [Field K] [NormedField W] [Fintype J] [DecidableEq J]
  [DecidableEq J'] (s : Subst J J' K) {σ : K →+* W} {z : J' → W}

/-- The renamed exponent of a support point is nonnegative where `z` vanishes. -/
theorem rename_nonneg_of_reg {f : Puiseux J K}
    (hreg : ∀ i ∈ f.support, ∀ j, j ∉ s.moved → z (s.ι j) = 0 → 0 ≤ i j) {i : J → ℤ}
    (hi : i ∈ f.support) (x : J') (hx : z x = 0) : 0 ≤ s.rename i x := by
  rw [s.rename_apply]
  refine Finset.sum_nonneg fun j hj => ?_
  obtain ⟨hjm, hjx⟩ := Finset.mem_filter.mp hj
  exact hreg i hi j (Finset.mem_compl.mp hjm) (by rw [hjx]; exact hx)

/-- The term of the substitution at a support point of a rooted series. -/
theorem term_of_mem {f : Puiseux J K} (hf : f ∈ s.Rooted) {i : J → ℤ} (hi : i ∈ f.support) :
    s.term f i = single (s.rename i) (f.coeff i) * s.prodU i := by
  rw [Subst.term, ite_eq_left (hf i hi)]

/-- The term of the substitution vanishes off the support. -/
theorem term_of_not_mem {f : Puiseux J K} {i : J → ℤ} (hi : i ∉ f.support) : s.term f i = 0 := by
  have h0 : f.coeff i = 0 := by
    by_contra h
    exact hi ((HahnSeries.mem_support f i).mpr h)
  unfold Subst.term
  split_ifs <;> simp [h0]

variable [Fintype J']

/-- A monomial at a point `p` that is `v j` on the moved and `y (ι j)` on the kept variables: the
renamed kept part times the moved powers. -/
theorem mon_subst {M : Type*} [CommGroupWithZero M] (p : J → M) (y : J' → M) (v : J → M)
    (hpm : ∀ j ∈ s.moved, p j = v j) (hpk : ∀ j, j ∉ s.moved → p j = y (s.ι j)) {i : J → ℤ}
    (hi : ∀ j ∈ s.moved, 0 ≤ i j) :
    mon p i = mon y (s.rename i) * ∏ j ∈ s.moved, v j ^ (i j).toNat := by
  have key (x : J') : ∏ j ∈ s.movedᶜ with s.ι j = x, y (s.ι j) ^ i j = y x ^ s.rename i x := by
    rw [s.rename_apply]
    by_cases hx : ∃ j, j ∉ s.moved ∧ s.ι j = x
    · obtain ⟨j, hj, rfl⟩ := hx
      have e : ({k ∈ s.movedᶜ | s.ι k = s.ι j} : Finset J) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton]
        exact ⟨fun h => s.ι_inj k j h.1 hj h.2, fun h => by subst h; exact ⟨hj, rfl⟩⟩
      rw [e, Finset.prod_singleton, Finset.sum_singleton]
    · simp only [not_exists, not_and] at hx
      have e : ({k ∈ s.movedᶜ | s.ι k = x} : Finset J) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and]
        exact hx k
      rw [e, Finset.prod_empty, Finset.sum_empty, zpow_zero]
  have h1 : ∏ j ∈ s.moved, p j ^ i j = ∏ j ∈ s.moved, v j ^ (i j).toNat :=
    Finset.prod_congr rfl fun j hj => by
      rw [hpm j hj, ← zpow_natCast, Int.toNat_of_nonneg (hi j hj)]
  have h2 : ∏ j ∈ s.movedᶜ, p j ^ i j = mon y (s.rename i) := by
    rw [mon, ← Finset.prod_fiberwise s.movedᶜ s.ι]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← key x]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hpk j (Finset.mem_compl.mp (Finset.mem_filter.mp hj).1)]
  rw [mon, ← Finset.prod_mul_prod_compl s.moved, h1, h2]
  exact mul_comm _ _

/-- The terms of `run f` at `z` are the (finite) sums of those of the terms of the substitution. -/
theorem hasSum_term_run (f : Puiseux J K) (a : J' → ℤ) :
    HasSum (fun i => term σ z (s.term f i) a) (term σ z (s.run f) a) := by
  have hfin : {i | (s.term f i).coeff a ≠ 0}.Finite := (s.family f).finite_co_support' a
  have hc : (s.run f).coeff a = ∑ i ∈ hfin.toFinset, (s.term f i).coeff a :=
    SummableFamily.coeff_hsum_eq_sum_of_subset (s := s.family f)
      (fun i hi => hfin.mem_toFinset.mpr hi)
  have hsum : term σ z (s.run f) a = ∑ i ∈ hfin.toFinset, term σ z (s.term f i) a := by
    simp only [term, hc, map_sum, Finset.sum_mul]
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  have h0 : (s.term f i).coeff a = 0 := by
    by_contra h
    exact hi (hfin.mem_toFinset.mpr h)
  simp [term, h0]

variable [CompleteSpace W]

omit [Fintype J] [DecidableEq J] [DecidableEq J'] in
/-- `prodU`: absolute convergence, value and `termNorm` bound. -/
theorem absolute_eval_prodU (hU : ∀ j ∈ s.moved, Absolute σ z (s.U j)) (i : J → ℤ) :
    Absolute σ z (s.prodU i) ∧
      eval σ z (s.prodU i) = ∏ j ∈ s.moved, eval σ z (s.U j) ^ (i j).toNat ∧
      termNorm σ z (s.prodU i) ≤ ∏ j ∈ s.moved, termNorm σ z (s.U j) ^ (i j).toNat :=
  absolute_eval_prod_pow s.moved s.U (fun j => (i j).toNat) hU

/-- The `i`-th term of the substitution converges absolutely at `z`, its value is the `i`-th term
of `f` at the substituted point, and its `termNorm` is bounded by the majorant. -/
theorem absolute_eval_term (hU : ∀ j ∈ s.moved, Absolute σ z (s.U j)) {f : Puiseux J K}
    (hf : f ∈ s.Rooted) (hreg : ∀ i ∈ f.support, ∀ j, j ∉ s.moved → z (s.ι j) = 0 → 0 ≤ i j)
    (i : J → ℤ) :
    Absolute σ z (s.term f i) ∧ eval σ z (s.term f i) = term σ (subPt s σ z) f i ∧
      termNorm σ z (s.term f i) ≤ ‖σ (f.coeff i)‖ * mon (majPt s σ z) i := by
  by_cases hi : i ∈ f.support
  · have hok := hf i hi
    obtain ⟨p1, p2, p3⟩ := absolute_eval_prodU s hU i
    have hs : Absolute σ z (single (s.rename i) (f.coeff i)) :=
      absolute_single _ (rename_nonneg_of_reg s hreg hi)
    rw [term_of_mem s hf hi]
    refine ⟨hs.mul p1, ?_, ?_⟩
    · rw [eval_mul hs p1, eval_single, p2, term,
        mon_subst s (subPt s σ z) z (fun j => eval σ z (s.U j)) (fun j hj => ite_eq_left hj)
          (fun j hj => ite_eq_right hj) hok, mul_assoc]
    · calc termNorm σ z (single (s.rename i) (f.coeff i) * s.prodU i)
          ≤ termNorm σ z (single (s.rename i) (f.coeff i)) * termNorm σ z (s.prodU i) :=
            termNorm_mul_le hs p1
        _ ≤ (‖σ (f.coeff i)‖ * ‖mon z (s.rename i)‖) *
              ∏ j ∈ s.moved, termNorm σ z (s.U j) ^ (i j).toNat := by
            rw [termNorm_single]
            exact mul_le_mul_of_nonneg_left p3 (by positivity)
        _ = ‖σ (f.coeff i)‖ * mon (majPt s σ z) i := by
            rw [norm_mon_eq_mon_norm, mon_subst s (majPt s σ z) (fun x => ‖z x‖)
              (fun j => termNorm σ z (s.U j)) (fun j hj => ite_eq_left hj)
              (fun j hj => ite_eq_right hj) hok, mul_assoc]
  · have h0 : f.coeff i = 0 := by
      by_contra h
      exact hi ((HahnSeries.mem_support f i).mpr h)
    rw [term_of_not_mem s hi]
    refine ⟨absolute_zero, by simp [term, h0], ?_⟩
    simp [termNorm, h0]

/-- The majorant bound: the `ℓ¹`-norm of the terms of the `i`-th term of the substitution is at
most `‖σ (f.coeff i)‖` times the monomial `i` at the majorant point. -/
theorem termNorm_term_le (hU : ∀ j ∈ s.moved, Absolute σ z (s.U j)) {f : Puiseux J K}
    (hf : f ∈ s.Rooted) (hreg : ∀ i ∈ f.support, ∀ j, j ∉ s.moved → z (s.ι j) = 0 → 0 ≤ i j)
    (i : J → ℤ) : termNorm σ z (s.term f i) ≤ ‖σ (f.coeff i)‖ * mon (majPt s σ z) i :=
  (absolute_eval_term s hU hf hreg i).2.2

/-- Evaluation commutes with the substitution: if the majorant series converges, `run f`
converges absolutely at `z`, with the value of `f` at the substituted point. -/
theorem eval_run (f : Puiseux J K) (hf : f ∈ s.Rooted)
    (hU : ∀ j ∈ s.moved, Absolute σ z (s.U j))
    (hreg : ∀ i ∈ f.support, ∀ j, j ∉ s.moved → z (s.ι j) = 0 → 0 ≤ i j)
    (hmaj : Summable fun i => ‖σ (f.coeff i)‖ * mon (majPt s σ z) i) :
    Absolute σ z (s.run f) ∧ eval σ z (s.run f) = eval σ (subPt s σ z) f := by
  have hT := absolute_eval_term s hU hf hreg
  -- The double family of the terms of the terms of the substitution.
  have hG : Summable fun p : (J → ℤ) × (J' → ℤ) => ‖term σ z (s.term f p.1) p.2‖ := by
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
      ⟨fun i => (hT i).1.summable, ?_⟩
    have hb : ∀ i, ∑' a, ‖term σ z (s.term f i) a‖ ≤ ‖σ (f.coeff i)‖ * mon (majPt s σ z) i :=
      fun i => (hT i).2.2
    exact hmaj.of_nonneg_of_le (fun i => tsum_nonneg fun _ => norm_nonneg _) hb
  obtain ⟨S, hS⟩ := hG.of_norm
  -- Grouped by `i`: the terms of `f` at the substituted point.
  have h1 : HasSum (term σ (subPt s σ z) f) S := by
    refine hS.prod_fiberwise fun i => ?_
    rw [← (hT i).2.1]
    exact (hT i).1.hasSum
  -- Grouped by `a`: the terms of `run f` at `z`.
  have hS' := (Equiv.prodComm (J' → ℤ) (J → ℤ)).hasSum_iff.mpr hS
  have hG' : Summable fun p : (J' → ℤ) × (J → ℤ) => ‖term σ z (s.term f p.2) p.1‖ :=
    hG.prod_symm
  have h2 : HasSum (term σ z (s.run f)) S :=
    hS'.prod_fiberwise fun a => hasSum_term_run s f a
  refine ⟨⟨?_, ?_⟩, h2.tsum_eq.trans h1.tsum_eq.symm⟩
  · intro a ha x hx
    have hc : (s.run f).coeff a = ∑ᶠ i, (s.term f i).coeff a := by
      rw [Subst.run, SummableFamily.coeff_hsum]
      rfl
    obtain ⟨i, hi⟩ : ∃ i, (s.term f i).coeff a ≠ 0 := by
      by_contra! H
      exact (HahnSeries.mem_support _ _).mp ha (by rw [hc]; simp [H])
    obtain ⟨hif, -, c, hc', rfl⟩ := s.support_term ((HahnSeries.mem_support _ _).mpr hi)
    exact add_nonneg (rename_nonneg_of_reg s hreg hif x hx) ((s.heavy_prodU i c hc').1 x)
  · refine hG'.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => ?_
    have hb : HasSum (fun i => ‖term σ z (s.term f i) a‖) (∑' i, ‖term σ z (s.term f i) a‖) :=
      (hG'.prod_factor a).hasSum
    have ha : HasSum (fun i => term σ z (s.term f i) a) (term σ z (s.run f) a) :=
      hasSum_term_run s f a
    exact ha.norm_le_of_bounded hb fun _ => le_rfl

/-- Under the hypotheses of `eval_run`, `f` converges absolutely at the substituted point. -/
theorem absolute_subPt (f : Puiseux J K) (hf : f ∈ s.Rooted)
    (hU : ∀ j ∈ s.moved, Absolute σ z (s.U j))
    (hreg : ∀ i ∈ f.support, ∀ j, j ∉ s.moved → z (s.ι j) = 0 → 0 ≤ i j)
    (hmaj : Summable fun i => ‖σ (f.coeff i)‖ * mon (majPt s σ z) i) :
    Absolute σ (subPt s σ z) f where
  regular i hi j hj := by
    by_cases hm : j ∈ s.moved
    · exact hf i hi j hm
    · exact hreg i hi j hm (by simpa [subPt, hm] using hj)
  summable := by
    refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    obtain ⟨h1, h2, h3⟩ := absolute_eval_term s hU hf hreg i
    rw [← h2]
    exact (norm_tsum_le_tsum_norm h1.summable).trans h3

end Run

end SectionConjecture.LogBound.Specialize
