import Mathlib.RingTheory.Ideal.Quotient.Index
import SectionConjecture.Standard.PadicFiniteExtension

/-!
# Pop's Lemma: valuations of fields with finitely many `p`-th power classes

Let `V` be a valuation ring of a field `K` of characteristic `0` such that `Kˣ / Kˣᵖ` is finite,
and suppose that some value `γ` with `|p| ≤ γ < 1` is not a `p`-th power in the value group.
Then `V / pV` is finite, so `V` is a p-valuation (`exists_isPValuation_of_finiteIndex`).

Call such a `γ` a *level* (`PopLemma.IsLevel`). If `|c|` is a level, then `1 + c` is not a `p`-th
power (`PopLemma.not_pow_eq_one_add`): for `w = 1 + b` one has `wᵖ = 1 + bᵖ + p b r` with
`r ∈ V`, and either `|bᵖ| > |p b|`, so that `|c| = |b|ᵖ`, or `|c| ≤ |p b| < |p|`. Hence:

* the residue field embeds into `Kˣ / Kˣᵖ`, by `r ↦ 1 + c r̃` for a fixed level `|c|`, so it is
  finite;
* distinct levels give distinct classes `1 + c`, so there are finitely many levels;
* the largest level `μ` is the largest value below `1`, so `V` is discrete with uniformizer `π`,
  `|π| = μ`; and some power `μⁿ` is at most `|p|`, since otherwise every `μ ^ (1 + k p)` would be a
  level.

So `V / pV` is a quotient of `V / πⁿV`, which is finite.

This is Pop's Lemma, F. Pop, *Galoissche Kennzeichnung p-adisch abgeschlossener Körper*, J. reine
angew. Math. 392 (1988), Kor. 2.7, in the form of L. Gitin, J. Koenigsmann and B. Stock,
arXiv:2602.08095v2, Lem. 3.20 (ii), (iii), p. 43, where `V` has rank one. Here the rank is
arbitrary, and the existence of a level replaces "not `p`-divisible".
-/

open IsLocalRing

namespace SectionConjecture.Standard

namespace PopLemma

variable {K : Type*} [Field K]

/-- A *level* of `V`: a value `γ` with `|p| ≤ γ < 1` that is not a `p`-th power. -/
def IsLevel (V : ValuationSubring K) (p : ℕ) (γ : V.ValueGroup) : Prop :=
  V.valuation (p : K) ≤ γ ∧ γ < 1 ∧ ∀ y : K, γ ≠ V.valuation y ^ p

variable {V : ValuationSubring K} {p : ℕ}

/-- If `|c|` is a level, then `1 + c` is not a `p`-th power. -/
theorem not_pow_eq_one_add (hp : p.Prime) (hp0 : (p : K) ≠ 0) {c : K}
    (hc : IsLevel V p (V.valuation c)) (w : K) : w ^ p ≠ 1 + c := by
  intro hw
  obtain ⟨hpc, hc1, hcp⟩ := hc
  set v := V.valuation
  have h1 : v (1 + c) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hw1 : v w ≤ 1 := by
    by_contra h
    have := one_lt_pow₀ (not_le.1 h) hp.ne_zero
    rw [← map_pow, hw, h1] at this
    exact lt_irrefl _ this
  have hbV : w - 1 ∈ V := sub_mem ((V.valuation_le_one_iff w).1 hw1) V.one_mem
  obtain ⟨r, hr⟩ := (Commute.all (1 : V) ⟨w - 1, hbV⟩).exists_add_pow_prime_eq hp
  have hr' := congrArg Subtype.val hr
  push_cast at hr'
  have hw' : (1 : K) + (w - 1) = w := by ring
  rw [hw'] at hr'
  have key : c = (w - 1) ^ p + p * (w - 1) * r := by linear_combination hr' - hw
  have hb1 : v (w - 1) ≤ 1 := (V.valuation_le_one_iff _).2 hbV
  have hpos : 0 < v (p : K) := (Valuation.pos_iff _).2 hp0
  have hpbr : v (p * (w - 1) * r) ≤ v p * v (w - 1) := by
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 r.2)
  rcases lt_or_ge (v p * v (w - 1)) (v (w - 1) ^ p) with h | h
  · refine hcp (w - 1) ?_
    rw [key, Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact hpbr.trans_lt h), map_pow]
  · have hle : v c ≤ v p * v (w - 1) := by
      rw [key]
      exact (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow]; exact h) hpbr)
    have hb : v (w - 1) = 1 := by
      refine le_antisymm hb1 ?_
      by_contra hlt
      have := mul_lt_of_lt_one_right hpos (not_le.1 hlt)
      exact (hpc.trans hle).not_gt this
    rw [hb, one_pow, mul_one] at h
    exact (hpc.trans_lt hc1).not_ge h

/-- If `(1 + x) / (1 + x')` is a `p`-th power, with `|x|, |x'| < 1`, then `|x - x'|` is not a
level. -/
theorem not_isLevel_sub (hp : p.Prime) (hp0 : (p : K) ≠ 0) {x x' : K} (hx' : V.valuation x' < 1)
    {z : K} (hz : z ^ p * (1 + x') = 1 + x) : ¬ IsLevel V p (V.valuation (x - x')) := by
  intro h
  have h1 : V.valuation (1 + x') = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have h0 : 1 + x' ≠ 0 := fun h0 ↦ by simp [h0] at h1
  have hc : V.valuation ((x - x') / (1 + x')) = V.valuation (x - x') := by
    rw [map_div₀, h1, div_one]
  refine not_pow_eq_one_add hp hp0 (hc ▸ h) z ?_
  field_simp
  linear_combination hz

/-- Equal classes modulo `p`-th powers give a `p`-th power quotient. -/
theorem exists_pow_mul_eq {a b : Kˣ}
    (h : (a : Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) = b) : ∃ z : K, z ^ p * a = b := by
  obtain ⟨z, hz⟩ := QuotientGroup.eq.1 h
  have hz' : z ^ p * a = b := by
    change z ^ p = a⁻¹ * b at hz
    rw [hz, mul_comm a⁻¹ b, inv_mul_cancel_right]
  exact ⟨z, by exact_mod_cast congrArg Units.val hz'⟩

end PopLemma

open PopLemma

/-- **Pop's Lemma.** Let `V` be a valuation ring of a field `K` of characteristic `0` such that
`Kˣ / Kˣᵖ` is finite. If some value `γ` with `|p| ≤ γ < 1` is not a `p`-th power in the value
group, then `V` is a p-valuation: `V / pV` is finite of order `p ^ d` with `d ≥ 1`. -/
theorem exists_isPValuation_of_finiteIndex {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] (V : ValuationSubring K) [(powMonoidHom p : Kˣ →* Kˣ).range.FiniteIndex]
    (hc : ∃ c : K, V.valuation (p : K) ≤ V.valuation c ∧ V.valuation c < 1 ∧
      ∀ y : K, V.valuation c ≠ V.valuation y ^ p) :
    ∃ d : ℕ, IsPValuation p d V := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  set v := V.valuation
  obtain ⟨c, hc⟩ := hc
  have hpos : 0 < v (p : K) := (Valuation.pos_iff _).2 hp0
  have hp1 : v (p : K) < 1 := hc.1.trans_lt hc.2.1
  set Q := Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range
  have h1 (x : K) (hx : v x < 1) : 1 + x ≠ 0 := by
    intro h0
    have : v (1 + x) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
    simp [h0] at this
  let cls (x : K) (hx : v x < 1) : Q := ((Units.mk0 _ (h1 x hx) : Kˣ) : Q)
  have hcls {x x' : K} (hx : v x < 1) (hx' : v x' < 1) (h : cls x hx = cls x' hx') :
      ¬ IsLevel V p (v (x' - x)) := by
    obtain ⟨z, hz⟩ := exists_pow_mul_eq h
    exact not_isLevel_sub hp hp0 hx hz
  -- the residue field is finite
  have hκ : Finite (ResidueField V) := by
    choose l hl using residue_surjective (R := V)
    have hl1 (r : ResidueField V) : v (c * l r) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (l r).2)).trans_lt hc.2.1
    refine Finite.of_injective (fun r ↦ cls _ (hl1 r)) fun r r' h ↦ ?_
    by_contra hne
    apply hcls (hl1 r) (hl1 r') h
    have hu : IsUnit (l r' - l r) := by
      rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_sub, hl, hl]
      exact sub_ne_zero.2 (Ne.symm hne)
    have hv : v ((l r' : K) - l r) = 1 := by
      have := (V.valuation_eq_one_iff _).1 hu
      simpa using this
    rw [← mul_sub, map_mul, hv, mul_one]
    exact hc
  -- there are finitely many levels
  set S := {γ : V.ValueGroup | IsLevel V p γ}
  choose s hs using V.valuation_surjective
  have hS : S.Finite := by
    rw [← Set.finite_coe_iff]
    have hs1 (γ : S) : v (s γ) < 1 := by rw [hs]; exact γ.2.2.1
    refine Finite.of_injective (fun γ ↦ cls _ (hs1 γ)) fun γ γ' h ↦ ?_
    by_contra hne
    apply hcls (hs1 γ) (hs1 γ') h
    have hne' : v (s γ) ≠ v (s γ') := by
      rw [hs, hs]
      exact fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · rw [Valuation.map_sub_eq_of_lt_left _ hlt, hs]
      exact γ'.2
    · rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt, hs]
      exact γ.2
  -- the largest level is the largest value below `1`
  obtain ⟨μ, hμS, hμmax⟩ := Set.exists_max_image S id hS ⟨_, hc⟩
  have hμpos : 0 < μ := hpos.trans_le hμS.1
  have hlargest (γ : V.ValueGroup) (hγ : γ < 1) : γ ≤ μ := by
    by_contra hμγ
    rw [not_le] at hμγ
    have hγ0 : 0 < γ := hμpos.trans hμγ
    by_cases hγp : ∀ y : K, γ ≠ v y ^ p
    · exact hμγ.not_ge (hμmax γ ⟨hμS.1.trans hμγ.le, hγ, hγp⟩)
    · push Not at hγp
      obtain ⟨y, hy⟩ := hγp
      have hlev : IsLevel V p (μ / γ) := by
        refine ⟨hμS.1.trans ?_, (div_lt_one₀ hγ0).2 hμγ, fun z hz ↦ hμS.2.2 (z * y) ?_⟩
        · rw [le_div_iff₀ hγ0]
          exact mul_le_of_le_one_right' hγ.le
        · rw [map_mul, mul_pow, ← hz, ← hy, div_mul_cancel₀ _ hγ0.ne']
      have := hμmax _ hlev
      simp only [id] at this
      rw [div_le_iff₀ hγ0] at this
      exact hγ.not_ge (le_of_mul_le_mul_left (by rwa [mul_one]) hμpos)
  -- some power of `μ` is at most `|p|`
  have hμ1 : μ < 1 := hμS.2.1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ ^ n ≤ v (p : K) := by
    by_contra h
    push Not at h
    have hmem (k : ℕ) : μ ^ (1 + k * p) ∈ S := by
      refine ⟨(h _).le, pow_lt_one₀ hμpos.le hμ1 (by omega), fun y hy ↦ ?_⟩
      set δ := v y / μ ^ k
      have hδ : δ ^ p = μ := by
        rw [div_pow, ← hy, ← pow_mul, pow_add, pow_one, mul_comm k p,
          mul_div_cancel_right₀ _ (pow_ne_zero _ hμpos.ne')]
      have hδ1 : δ < 1 := by
        by_contra h1
        exact hμ1.not_ge (hδ ▸ one_le_pow₀ (not_lt.1 h1))
      have h2 := pow_le_pow_left₀ zero_le (hlargest δ hδ1) p
      rw [hδ] at h2
      exact (pow_lt_self_of_lt_one₀ hμpos hμ1 hp.one_lt).not_ge h2
    exact hS.not_infinite (Set.infinite_of_injective_forall_mem
      (fun k l hkl ↦ by
        have := (pow_right_strictAnti₀ hμpos hμ1).injective hkl
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by omega)) hmem)
  -- `V` is discrete with uniformizer `π`
  obtain ⟨π, hπ⟩ := V.valuation_surjective μ
  have hπV : π ∈ V := (V.valuation_le_one_iff _).1 (hπ ▸ hμ1.le)
  have hm : maximalIdeal V = Ideal.span {⟨π, hπV⟩} := by
    ext x
    rw [ValuationSubring.valuation_lt_one_iff, Ideal.mem_span_singleton']
    constructor
    · intro hx
      have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact hμpos.ne' hπ.symm
      have hxπ : (x : K) / π ∈ V := by
        rw [← V.valuation_le_one_iff, map_div₀, hπ, div_le_one₀ hμpos]
        exact hlargest _ hx
      exact ⟨⟨_, hxπ⟩, Subtype.ext (div_mul_cancel₀ _ hπ0)⟩
    · rintro ⟨y, rfl⟩
      change v ((y : K) * π) < 1
      rw [map_mul, hπ]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 y.2)).trans_lt hμ1
  -- `V / pV` is finite
  have hfin : Finite (V ⧸ Ideal.span {(p : V)}) := by
    have : Finite (V ⧸ maximalIdeal V) := hκ
    have := Ideal.finite_quotient_pow (I := maximalIdeal V) 
      (hm ▸ Submodule.fg_span_singleton _) n
    have hle : maximalIdeal V ^ n ≤ Ideal.span {(p : V)} := by
      rw [hm, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
      have hq : (π ^ n / p : K) ∈ V := by
        rw [← V.valuation_le_one_iff, map_div₀, map_pow, hπ, div_le_one₀ hpos]
        exact hn
      refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
      change π ^ n = (p : K) * (π ^ n / p)
      rw [mul_div_cancel₀ _ hp0]
    exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)
  obtain ⟨d, hd⟩ := exists_natCard_eq_pow p (Q := V ⧸ Ideal.span {(p : V)}) fun x ↦ by
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : V)})),
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul]
  refine ⟨d, ⟨inferInstance, Nat.pos_of_ne_zero fun hd0 ↦ ?_, hd⟩⟩
  rw [hd0, pow_zero, Nat.card_eq_one_iff_unique] at hd
  have := hd.1
  rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top] at this
  have h := (V.valuation_eq_one_iff _).1 this
  exact hp1.ne (by simpa using h)

end SectionConjecture.Standard
