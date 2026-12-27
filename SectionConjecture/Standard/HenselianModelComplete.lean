import Mathlib.FieldTheory.Perfect
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.RingTheory.Henselian
import SectionConjecture.Standard.ApproximateLift
import SectionConjecture.Standard.EmbeddingTheorem
import SectionConjecture.Standard.ValuationRingFormula
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Model completeness of finitely ramified Henselian fields valued in a `ℤ`-group

We follow J. Derakhshan and A. Macintyre, Confluentes Math. 15 (2023), 137–147. Their Lemma 2.3
(the valuation ring is defined by `∃ y, 1 + p xⁿ = yⁿ`) and Corollary 2.4 (an embedding of
models is an embedding of valued fields) are proved here. Model completeness then follows from
the transfer of the hypotheses to every model, and from the embedding theorem of their §3
(`exists_elementaryEmbedding_of_henselian`), for which we give a different proof, without saturated
models.
-/

namespace SectionConjecture.Standard

open FirstOrder
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- A `ℤ`-group, written multiplicatively: an ordered abelian group with a least element
`ϖ > 1` such that every element is `ϖ ^ k` times an `n`-th power for some `k < n`. These are
the ordered abelian groups elementarily equivalent to `ℤ` (Presburger's axioms). -/
def IsPresburgerGroup (Γ : Type*) [CommGroup Γ] [LinearOrder Γ] : Prop :=
  ∃ ϖ : Γ, 1 < ϖ ∧ (∀ γ : Γ, 1 < γ → ϖ ≤ γ) ∧
    ∀ n : ℕ, 0 < n → ∀ γ : Γ, ∃ k < n, ∃ δ : Γ, γ = ϖ ^ k * δ ^ n

section Definability

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- If `γ < 1` and `|x| ≤ γⁿ`, then `γ, …, γⁿ` are `n` distinct values in `[|x|, 1)`. -/
theorem le_natCard_of_valuation_le_pow {x : K}
    (hram : {γ : V.ValueGroup | V.valuation x ≤ γ ∧ γ < 1}.Finite) {γ : V.ValueGroup}
    (h0 : γ ≠ 0) (h1 : γ < 1) {n : ℕ} (hn : V.valuation x ≤ γ ^ n) :
    n ≤ Nat.card {γ : V.ValueGroup | V.valuation x ≤ γ ∧ γ < 1} := by
  have hanti : StrictAnti (fun k : ℕ ↦ γ ^ k) := pow_right_strictAnti₀ (zero_lt_iff.mpr h0) h1
  have hsub : (fun k : ℕ ↦ γ ^ k) '' Set.Icc 1 n ⊆
      {γ : V.ValueGroup | V.valuation x ≤ γ ∧ γ < 1} := by
    rintro _ ⟨k, ⟨hk1, hkn⟩, rfl⟩
    exact ⟨hn.trans (hanti.antitone hkn), pow_lt_one₀ zero_le h1 (by omega)⟩
  rw [Nat.card_coe_set_eq]
  calc n = (Set.Icc 1 n).ncard := by simp [Set.ncard_eq_toFinset_card']
    _ = _ := (Set.ncard_image_of_injective _ hanti.injective).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hram

/-- If `[|x|, 1)` holds fewer than `n` values, then `γⁿ < |x|` for every `γ < 1`. -/
theorem pow_lt_valuation_of_natCard_lt {x : K}
    (hram : {γ : V.ValueGroup | V.valuation x ≤ γ ∧ γ < 1}.Finite) (hx : V.valuation x ≠ 0)
    {n : ℕ} (hn : Nat.card {γ : V.ValueGroup | V.valuation x ≤ γ ∧ γ < 1} < n)
    {γ : V.ValueGroup} (h1 : γ < 1) : γ ^ n < V.valuation x := by
  rcases eq_or_ne γ 0 with rfl | h0
  · rw [zero_pow (by omega)]
    exact zero_lt_iff.mpr hx
  · by_contra h
    exact (le_natCard_of_valuation_le_pow V hram h0 h1 (not_lt.mp h)).not_gt hn

/-- The maximal ideal is contained in `{w | wⁿ / p ∈ V}` once `n` exceeds the ramification
index. -/
theorem pow_div_mem_of_natCard_lt (p : ℕ) [CharZero K]
    (hram : {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}.Finite)
    {n : ℕ} (hn : Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1} < n)
    (hp0 : p ≠ 0) {w : K} (hw : V.valuation w < 1) : w ^ n / p ∈ V := by
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have hv : V.valuation (p : K) ≠ 0 := (map_ne_zero _).mpr hp
  rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (zero_lt_iff.mpr hv)]
  exact (pow_lt_valuation_of_natCard_lt V hram hv hn hw).le

/-- Derakhshan–Macintyre, Lemma 2.3 (1): in a Henselian valued field of characteristic zero with
residue characteristic `p` and ramification index `e`, the valuation ring is defined by
`∃ y, 1 + p xⁿ = yⁿ` for every `n > e` prime to `p`. -/
theorem mem_iff_exists_one_add_mul_pow_eq_pow (p : ℕ) [Fact p.Prime] [CharZero K]
    [HenselianLocalRing V] (hp : V.valuation (p : K) < 1)
    (hram : {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}.Finite)
    {n : ℕ} (hn : Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1} < n)
    (hpn : ¬ p ∣ n) (x : K) : x ∈ V ↔ ∃ y : K, 1 + p * x ^ n = y ^ n := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hv : V.valuation (p : K) ≠ 0 := (map_ne_zero _).mpr hp0
  have hn0 : n ≠ 0 := by omega
  constructor
  · intro hx
    let a : V := ⟨x, hx⟩
    have hpm : (p : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [ValuationSubring.valuation_lt_one_iff]
      simpa using hp
    have hunit : IsUnit (n : V) := by
      by_contra hnu
      have hnm : (n : V) ∈ IsLocalRing.maximalIdeal V := hnu
      obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpn)).symm)
      have h1 : ((u * p + w * n : ℤ) : V) ∈ IsLocalRing.maximalIdeal V := by
        push_cast
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpm) (Ideal.mul_mem_left _ _ hnm)
      rw [huw, Int.cast_one] at h1
      exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    obtain ⟨b, hb, -⟩ := HenselianLocalRing.is_henselian
      (Polynomial.X ^ n - Polynomial.C (1 + p * a ^ n)) (Polynomial.monic_X_pow_sub_C _ hn0) 1
      (by simpa using Ideal.mul_mem_right _ _ hpm)
      (by rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_X_pow]; simpa using hunit)
    refine ⟨b, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hb
    have hb' := congrArg (fun z : V ↦ (z : K)) (sub_eq_zero.mp hb)
    simpa [a] using hb'.symm
  · rintro ⟨y, hy⟩
    by_contra hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx V.zero_mem
    have hw : V.valuation x⁻¹ < 1 := by
      rcases V.mem_or_inv_mem x with h | h
      · exact absurd h hx
      · rcases (V.valuation_le_one_iff _).mpr h |>.lt_or_eq with h' | h'
        · exact h'
        · exact absurd ((V.valuation_le_one_iff x).mp
            (by rw [map_inv₀, inv_eq_one] at h'; exact h'.le)) hx
    have hlt := pow_lt_valuation_of_natCard_lt V hram hv hn hw
    have hz : (y * x⁻¹) ^ n = p + x⁻¹ ^ n := by
      rw [mul_pow, ← hy, add_mul, one_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow,
        mul_one, add_comm]
    have hvz : V.valuation (y * x⁻¹) ^ n = V.valuation (p : K) := by
      rw [← map_pow, hz, Valuation.map_add_eq_of_lt_left _ (by rwa [map_pow])]
    have hz1 : V.valuation (y * x⁻¹) < 1 := by
      rw [← pow_lt_one_iff hn0, hvz]
      exact hp
    exact (pow_lt_valuation_of_natCard_lt V hram hv hn hz1).ne hvz

end Definability

/-- Derakhshan–Macintyre, Corollary 2.4, for a ring homomorphism: if the valuation rings of
`A` and `B` are defined by the same formula `∃ y, 1 + p xⁿ = yⁿ`, with `n` larger than the
ramification index of `A`, then `i` maps the valuation ring of `A` onto the trace of that of
`B`. -/
theorem mem_iff_map_mem_of_forall_mem_iff (p : ℕ) {A B : Type*} [Field A] [Field B] [CharZero A]
    (VA : ValuationSubring A) (VB : ValuationSubring B)
    (hramA : {γ : VA.ValueGroup | VA.valuation (p : A) ≤ γ ∧ γ < 1}.Finite)
    {n : ℕ} (hn : Nat.card {γ : VA.ValueGroup | VA.valuation (p : A) ≤ γ ∧ γ < 1} < n)
    (hp0 : p ≠ 0) (hpB : VB.valuation (p : B) < 1)
    (hA : ∀ x : A, x ∈ VA ↔ ∃ y : A, 1 + p * x ^ n = y ^ n)
    (hB : ∀ x : B, x ∈ VB ↔ ∃ y : B, 1 + p * x ^ n = y ^ n) (i : A →+* B) (x : A) :
    x ∈ VA ↔ i x ∈ VB := by
  have hmap : ∀ z : A, z ∈ VA → i z ∈ VB := by
    intro z hz
    obtain ⟨y, hy⟩ := (hA z).mp hz
    exact (hB _).mpr ⟨i y, by simpa using congrArg i hy⟩
  refine ⟨hmap x, fun hix ↦ ?_⟩
  by_contra hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx VA.zero_mem
  have hw : VA.valuation x⁻¹ < 1 := by
    rcases VA.mem_or_inv_mem x with h | h
    · exact absurd h hx
    · rcases (VA.valuation_le_one_iff _).mpr h |>.lt_or_eq with h' | h'
      · exact h'
      · exact absurd ((VA.valuation_le_one_iff x).mp
          (by rw [map_inv₀, inv_eq_one] at h'; exact h'.le)) hx
  have hu := hmap _ (pow_div_mem_of_natCard_lt VA p hramA hn hp0 hw)
  have hpA : (p : A) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have hiu : i (x⁻¹ ^ n / p) * p = (i x)⁻¹ ^ n := by
    rw [← map_natCast i p, ← map_mul, div_mul_cancel₀ _ hpA, map_pow, map_inv₀]
  have h1 : VB.valuation ((i x)⁻¹) ^ n < 1 := by
    rw [← map_pow, ← hiu, map_mul]
    calc _ ≤ 1 * VB.valuation (p : B) := by
          gcongr; exact (VB.valuation_le_one_iff _).mpr hu
      _ < 1 := by rwa [one_mul]
  have h2 : VB.valuation ((i x)⁻¹) < 1 := (pow_lt_one_iff (by omega)).mp h1
  have h3 : VB.valuation (i x) ≤ 1 := (VB.valuation_le_one_iff _).mpr hix
  have hix0 : i x ≠ 0 := (map_ne_zero i).mpr hx0
  rw [map_inv₀] at h2
  exact ((one_le_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hix0))).mpr h3).not_gt h2

/-- If `|p| < 1`, the residue field has characteristic `p`. -/
theorem charP_residueField_of_valuation_lt_one (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (V : ValuationSubring K) (hp : V.valuation (p : K) < 1) :
    CharP (IsLocalRing.ResidueField V) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).mpr ?_
  rw [← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  simpa using hp

/-- **Standard result.** The hypotheses of Derakhshan–Macintyre's Theorem 1.1 transfer to every
field `A` elementarily equivalent to `K` in the language of rings, once the valuation ring is
defined by a fixed existential formula `∃ y, 1 + p xⁿ = yⁿ` (J. Derakhshan and A. Macintyre,
Confluentes Math. 15 (2023), Lemma 2.3 and the Note after it, p. 141; this is how the proof of
Theorem 1.1 starts, p. 141). The formula interprets the valued field, its residue field and its
value group in `K`, so each property below is expressed by `L_ring`-sentences (W. Hodges,
*Model theory*, CUP 1993, Theorem 5.3.2, the reduction theorem): characteristic zero;
Henselianity, one sentence per degree; `p` in the maximal ideal; perfectness of the residue
field; exactly `e` values in `[|p|, 1)`; the Presburger axioms, with `ϖ` the least value
above `1`; and every sentence true in the residue field.

The transfer of each property is proved in `SectionConjecture.Standard.ValuationRingFormula`. -/
theorem exists_valuationSubring_of_elementarilyEquivalent (p : ℕ) [Fact p.Prime] {K : Type}
    [Field K] [CharZero K] (V : ValuationSubring K) [HenselianLocalRing V]
    [PerfectField (IsLocalRing.ResidueField V)] (hp : V.valuation (p : K) < 1)
    (hram : {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}.Finite)
    (hZ : IsPresburgerGroup V.ValueGroupˣ) (n : ℕ)
    (hn : ∀ x : K, x ∈ V ↔ ∃ y : K, 1 + p * x ^ n = y ^ n)
    (A : Type) [Field A] (hA : A ≅[Language.ring] K) :
    ∃ W : ValuationSubring A, (∀ x : A, x ∈ W ↔ ∃ y : A, 1 + p * x ^ n = y ^ n) ∧
      CharZero A ∧ HenselianLocalRing W ∧ PerfectField (IsLocalRing.ResidueField W) ∧
      W.valuation (p : A) < 1 ∧
      {γ : W.ValueGroup | W.valuation (p : A) ≤ γ ∧ γ < 1}.Finite ∧
      Nat.card {γ : W.ValueGroup | W.valuation (p : A) ≤ γ ∧ γ < 1} =
        Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1} ∧
      IsPresburgerGroup W.ValueGroupˣ ∧
      (IsLocalRing.ResidueField W ≅[Language.ring] IsLocalRing.ResidueField V) := by
  let D : ∀ (F : Type) [Field F], F → Prop := fun F _ x ↦ ∃ y : F, 1 + p * x ^ n = y ^ n
  have hD : IsRingPredicate D :=
    .ex (.eq (.add .one (.mul (.natCast p) (.pow (.var _) n))) (.pow (.var _) n))
  obtain ⟨W, hW⟩ := exists_valuationSubring_of_isRingPredicate hD hA hn
  have hpW := valuation_natCast_lt_one_of_elementarilyEquivalent hD hA hn hW hp
  have hres := residueField_elementarilyEquivalent hD hA hn hW
  obtain ⟨hfin, hcard⟩ := finite_and_natCard_of_elementarilyEquivalent hD hA hn hW p hram
  have hcharV := charP_residueField_of_valuation_lt_one p V hp
  have hcharW := charP_residueField_of_valuation_lt_one p W hpW
  have hperf : PerfectField (IsLocalRing.ResidueField W) := by
    have := PerfectField.toPerfectRing (K := IsLocalRing.ResidueField V) p
    have h : IsRingFormula (α := Empty) fun F _ _ ↦ ∀ y : F, ∃ x : F, x ^ p = y :=
      .all (.ex (.eq (.pow (.var _) p) (.var _)))
    have := PerfectRing.ofSurjective (IsLocalRing.ResidueField W) p
      ((h.transfer hres).mpr (surjective_frobenius (IsLocalRing.ResidueField V) p))
    exact PerfectRing.toPerfectField _ p
  exact ⟨W, hW, charZero_of_elementarilyEquivalent hA,
    henselianLocalRing_of_elementarilyEquivalent hD hA hn hW, hperf, hpW, hfin, hcard,
    presburger_of_elementarilyEquivalent hD hA hn hW hZ, hres⟩

section Uniformizer

/-- A valuation ring whose value group is a `ℤ`-group has a uniformizer. -/
theorem exists_uniformizer_of_isPresburgerGroup {K : Type*} [Field K] (V : ValuationSubring K)
    (hZ : IsPresburgerGroup V.ValueGroupˣ) :
    ∃ π : K, π ≠ 0 ∧ ∀ x, V.valuation x < 1 ↔ V.valuation x ≤ V.valuation π := by
  obtain ⟨ϖ, hϖ, hmin, -⟩ := hZ
  obtain ⟨π, hπ⟩ := V.valuation_surjective ((ϖ⁻¹ : V.ValueGroupˣ) : V.ValueGroup)
  have hπ1 : V.valuation π < 1 := by
    rw [hπ, ← Units.val_one, Units.val_lt_val]
    exact inv_lt_one'.mpr hϖ
  refine ⟨π, fun h ↦ (ϖ⁻¹).ne_zero (by rw [← hπ, h, map_zero]), fun x ↦ ⟨fun hx ↦ ?_,
    fun hx ↦ hx.trans_lt hπ1⟩⟩
  rcases eq_or_ne (V.valuation x) 0 with h0 | h0
  · rw [h0]; exact zero_le
  have h1 : (Units.mk0 _ h0)⁻¹ > 1 := one_lt_inv'.mpr (by rwa [← Units.val_lt_val])
  have h2 := le_inv'.mp (hmin _ h1)
  rw [hπ]
  exact Units.val_le_val.mpr h2

/-- If the value group is a `ℤ`-group, every nonzero element is an `n`-th power up to a factor whose
value is bounded by powers of `p`: the value group modulo that of `p` is divisible. -/
theorem exists_root_mod_pow {K : Type*} [Field K] (V : ValuationSubring K) {ϖ : K}
    (hϖ : V.valuation ϖ < 1) (hϖ0 : ϖ ≠ 0) (hZ : IsPresburgerGroup V.ValueGroupˣ) {a : K}
    (ha : a ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ ϖ ^ n * (a / b ^ n) ∈ V ∧ ϖ ^ n * (b ^ n / a) ∈ V := by
  obtain ⟨τ, hτ, hmin, hdiv⟩ := hZ
  obtain ⟨k, hk, δ, hδ⟩ := hdiv n (Nat.pos_of_ne_zero hn)
    (Units.mk0 (V.valuation a) ((map_ne_zero _).mpr ha))
  obtain ⟨b, hb⟩ := V.valuation_surjective (δ : V.ValueGroup)
  have hb0 : b ≠ 0 := fun h ↦ δ.ne_zero (by rw [← hb, h, map_zero])
  let ρ : V.ValueGroupˣ := Units.mk0 (V.valuation ϖ) ((map_ne_zero _).mpr hϖ0)
  have hρ : τ ≤ ρ⁻¹ := hmin _ (one_lt_inv'.mpr (by rwa [← Units.val_lt_val]))
  have hρ1 : ρ * τ ≤ 1 := by
    have := mul_le_mul_right hρ ρ
    rwa [mul_inv_cancel] at this
  have ha' : V.valuation (a / b ^ n) = ((τ ^ k : V.ValueGroupˣ) : V.ValueGroup) := by
    have h1 := congrArg Units.val hδ
    rw [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val δ, ← hb] at h1
    rw [map_div₀, h1, map_pow, mul_div_cancel_right₀ _
      (pow_ne_zero _ ((map_ne_zero _).mpr hb0))]
  have hρn : V.valuation (ϖ ^ n) = ((ρ ^ n : V.ValueGroupˣ) : V.ValueGroup) := by
    rw [map_pow, Units.val_pow_eq_pow_val]; rfl
  refine ⟨b, hb0, ?_, ?_⟩
  · rw [← V.valuation_le_one_iff, map_mul, ha', hρn, ← Units.val_mul, ← Units.val_one,
      Units.val_le_val]
    calc ρ ^ n * τ ^ k ≤ ρ ^ n * τ ^ n := mul_le_mul_right (pow_le_pow_right' hτ.le hk.le) _
      _ = (ρ * τ) ^ n := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one' hρ1 n
  · rw [show b ^ n / a = (a / b ^ n)⁻¹ by rw [inv_div], ← V.valuation_le_one_iff, map_mul, map_inv₀,
      ha', hρn, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← Units.val_one, Units.val_le_val]
    refine mul_le_one' (pow_le_one' ?_ n) (inv_le_one'.mpr (one_le_pow_of_one_le' hτ.le k))
    rw [← Units.val_le_val]; exact hϖ.le

variable {K L : Type*} [Field K] [Field L] {V : ValuationSubring K} {W : ValuationSubring L}
  (i : K →+* L) (hi : ∀ x : K, x ∈ V ↔ i x ∈ W)
include hi

theorem valuation_le_iff_of_mem_iff (x y : K) :
    W.valuation (i x) ≤ W.valuation (i y) ↔ V.valuation x ≤ V.valuation y := by
  have h : W.comap i = V := ValuationSubring.ext _ _ fun x ↦ (hi x).symm
  rw [valuation_map_le_iff, h]

/-- A uniformizer of `V` is a uniformizer of `W` if the ramification indices are the same: the map
between the sets of values in `[|p|, 1)` is bijective. -/
theorem uniformizer_of_natCard_eq {p : ℕ} (hpW : W.valuation (p : L) < 1)
    (hramW : {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1}.Finite)
    (he : Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1} =
      Nat.card {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1})
    (hZW : IsPresburgerGroup W.ValueGroupˣ) {π : K}
    (hπ : ∀ x, V.valuation x < 1 ↔ V.valuation x ≤ V.valuation π) (x : L) :
    W.valuation x < 1 ↔ W.valuation x ≤ W.valuation (i π) := by
  have hle := valuation_le_iff_of_mem_iff i hi
  have hlt : ∀ x : K, W.valuation (i x) < 1 ↔ V.valuation x < 1 := fun x ↦ by
    have := not_congr (hle 1 x)
    simpa using this
  obtain ⟨ω, -, hω⟩ := exists_uniformizer_of_isPresburgerGroup W hZW
  let S := {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}
  let S' := {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1}
  choose u hu using V.valuation_surjective
  have hmaps : Set.MapsTo (fun γ ↦ W.valuation (i (u γ))) S S' := fun γ hγ ↦ by
    refine ⟨?_, (hlt _).mpr (by rw [hu]; exact hγ.2)⟩
    rw [← map_natCast i, hle, hu]
    exact hγ.1
  have hinj : Set.InjOn (fun γ ↦ W.valuation (i (u γ))) S := fun γ _ γ' _ h ↦ by
    have h1 := (hle _ _).mp h.le
    have h2 := (hle _ _).mp h.ge
    rw [hu, hu] at h1 h2
    exact le_antisymm h1 h2
  have hsurj : (fun γ ↦ W.valuation (i (u γ))) '' S = S' :=
    Set.eq_of_subset_of_ncard_le hmaps.image_subset (by
      rw [hinj.ncard_image, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact he.ge) hramW
  obtain ⟨γ, hγ, hγω⟩ := hsurj.ge
    (show W.valuation ω ∈ S' from ⟨(hω _).mp hpW, (hω ω).mpr le_rfl⟩)
  have h1 : W.valuation ω ≤ W.valuation (i π) := by
    rw [← hγω]
    refine (hle _ _).mpr ((hπ _).mp ?_)
    rw [hu]; exact hγ.2
  have h2 : W.valuation (i π) < 1 := (hlt π).mpr ((hπ π).mpr le_rfl)
  exact ⟨fun hx ↦ ((hω x).mp hx).trans h1, fun hx ↦ hx.trans_lt h2⟩

end Uniformizer

/-- The hypotheses of the theorem below, for the formula `∃ y, 1 + p xⁿ = yⁿ`. -/
def IsHenselianPair (p n : ℕ) (K L : Type) [Field K] [Field L] (i : K →+* L) : Prop :=
  ∃ (V : ValuationSubring K) (W : ValuationSubring L),
    (∀ x : K, x ∈ V ↔ ∃ y : K, 1 + p * x ^ n = y ^ n) ∧
    (∀ x : L, x ∈ W ↔ ∃ y : L, 1 + p * x ^ n = y ^ n) ∧
    (CharZero K ∧ CharZero L) ∧ (HenselianLocalRing V ∧ HenselianLocalRing W) ∧
    (PerfectField (IsLocalRing.ResidueField V) ∧ PerfectField (IsLocalRing.ResidueField W)) ∧
    (V.valuation (p : K) < 1 ∧ W.valuation (p : L) < 1) ∧
    ({γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}.Finite ∧
      {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1}.Finite) ∧
    (Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1} =
      Nat.card {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1} ∧
      Nat.card {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1} < n) ∧
    (IsPresburgerGroup V.ValueGroupˣ ∧ IsPresburgerGroup W.ValueGroupˣ) ∧
    ∃ hi : ∀ x : K, x ∈ V ↔ i x ∈ W,
      ∃ f : IsLocalRing.ResidueField V ↪ₑ[Language.ring] IsLocalRing.ResidueField W,
        ∀ x : V, f (IsLocalRing.residue V x) = IsLocalRing.residue W ⟨i x, (hi x).mp x.2⟩

/-- The main step: `L` embeds over `K` in an elementary extension `M` of `K`, and `L → M` satisfies
the same hypotheses as `K → L`. -/
theorem IsHenselianPair.exists_extension {p n : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L]
    {i : K →+* L} (h : IsHenselianPair p n K L i) :
    ∃ (M : ElemExt K) (φ : L →+* M), (∀ x, φ (i x) = M.hom x) ∧ IsHenselianPair p n L M φ := by
  obtain ⟨V, W, hV, hW, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨hpV, hpW⟩, ⟨hramV, hramW⟩,
    ⟨he, hen⟩, ⟨hZV, hZW⟩, hi, f, hf⟩ := h
  let D : ∀ (F : Type) [Field F], F → Prop := fun F _ x ↦ ∃ y : F, 1 + p * x ^ n = y ^ n
  have hD : IsRingPredicate D :=
    .ex (.eq (.add .one (.mul (.natCast p) (.pow (.var _) n))) (.pow (.var _) n))
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- the valuation rings of the elementary extensions of `K`
  have hext := fun M : ElemExt K ↦ exists_valuationSubring_of_elementarilyEquivalent p V hpV hramV
    hZV n hV M M.elementarilyEquivalent
  choose R hR hchar hhens hperf hpR hramR heR hZR hresR using hext
  -- embed the residue field of `L` in that of an elementary extension `M₀`
  obtain ⟨M₀, a₀, ha₀, ha₀f, ha₀κ⟩ := exists_residue_extension hD V hV f
  obtain ⟨j, hj⟩ := exists_elementary_residue hD (R M₀) (hR M₀) a₀ (fun r ↦ (hR M₀ _).mpr (ha₀ r))
    ha₀f
  -- lift the embedding modulo the powers of `p`
  have hroots : ∀ {F : Type} [Field F] [CharZero F] (V : ValuationSubring F)
      [PerfectField (IsLocalRing.ResidueField V)], V.valuation (p : F) < 1 →
      ∀ x : IsLocalRing.ResidueField V, ∃ y, y ^ p = x := by
    intro F _ _ V _ hp
    have := charP_residueField_of_valuation_lt_one p V hp
    have := PerfectField.toPerfectRing (K := IsLocalRing.ResidueField V) p
    exact surjective_frobenius (IsLocalRing.ResidueField V) p
  obtain ⟨π, hπ0, hπ⟩ := exists_uniformizer_of_isPresburgerGroup V hZV
  have hπm := (pow_lt_valuation_of_natCard_lt V hramV ((map_ne_zero _).mpr hpK) (Nat.lt_succ_self _)
    ((hπ π).mpr le_rfl)).le
  rw [← map_pow] at hπm
  obtain ⟨N₁, a, ha, haκ, hadd, hmul, hares⟩ := exists_approximate_hom hD hV i hi hπ0 hπ
    (uniformizer_of_natCard_eq i hi hpW hramW he hZW hπ) hpV hπm (hroots V hpV) (hroots W hpW)
    (hR M₀) (ringHomOfElementary j) a₀ (fun r ↦ (hR M₀ _).mpr (ha₀ r)) hj
    (fun κ h ↦ by
      have := ha₀κ ⟨κ, (hi κ).mpr h⟩
      rwa [hf] at this)
  -- the embedding theorem
  let N : ElemExt K := M₀.trans N₁
  let T : Approximation p W N :=
    { D := D
      isRingPredicate := hD
      ring := fun M ↦ R (N.trans M)
      mem_ring := fun M ↦ hR (N.trans M)
      henselian := fun M ↦ hhens (N.trans M)
      valuation_lt_one := fun M ↦ hpR (N.trans M)
      a := a
      a_mem := ha
      a_one := fun n ↦ by
        have := haκ 1 (one_mem V) n
        rwa [map_one, map_one, map_one] at this
      a_add := hadd
      a_mul := hmul }
  have : CharZero N := hchar N
  have hcoarse : ∀ {a b : L}, b ≠ 0 → ∀ n m : ℕ, a ≠ 0 → (p : L) ^ m * (a / b ^ n) ∈ W →
      (p : L) ^ m * (b ^ n / a) ∈ W → (coarse W (p : L) (natCast_mem _ p)).valuation a =
        (coarse W (p : L) (natCast_mem _ p)).valuation b ^ n := by
    intro a b hb n m ha h1 h2
    have h3 : 0 < (coarse W (p : L) (natCast_mem _ p)).valuation a := (Valuation.pos_iff _).mpr ha
    have h4 : 0 < (coarse W (p : L) (natCast_mem _ p)).valuation (b ^ n) :=
      (Valuation.pos_iff _).mpr (pow_ne_zero _ hb)
    have h5 : a / b ^ n ∈ coarse W (p : L) (natCast_mem _ p) := ⟨m, h1⟩
    have h6 : b ^ n / a ∈ coarse W (p : L) (natCast_mem _ p) := ⟨m, h2⟩
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ h4] at h5
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ h3] at h6
    rw [← map_pow]
    exact le_antisymm h5 h6
  obtain ⟨M₂, φ, hφκ, hφ⟩ := T.exists_ringHom (i := i) (e := N.hom) hpW
    (fun a ha n hn ↦ by
      obtain ⟨b, hb, h1, h2⟩ := exists_root_mod_pow W hpW hpL hZW ha hn
      exact ⟨b, hcoarse hb n n ha h1 h2⟩)
    (fun a ha n hn ↦ by
      obtain ⟨b, hb, h1, h2⟩ := exists_root_mod_pow V hpV hpK hZV ha hn
      refine ⟨b, hcoarse ((map_ne_zero i).mpr hb) n n ((map_ne_zero i).mpr ha) ?_ ?_⟩
      · simpa using (hi _).mp h1
      · simpa using (hi _).mp h2)
    (fun κ hκ n ↦ by
      have := haκ κ ((hi κ).mpr hκ) n
      rw [valueLE_iff (D := D) (hR N), Valuation.map_sub_swap, ← valueLE_iff (D := D) (hR N)]
      exact this)
  let M : ElemExt K := N.trans M₂
  have : CharZero M := hchar M
  -- the embedding of residue fields
  let t : M₀ →+* M := (N.transHom M₂).comp (M₀.transHom N₁)
  have ht : ∀ {P : ∀ (F : Type) [Field F], (IsLocalRing.ResidueField W → F) → Prop},
      IsRingFormula P → P M₀ a₀ → P M fun r ↦ t (a₀ r) := fun hP h ↦
    (ElemExt.iff_of_isRingFormula (N := N) hP M₂ _).mpr
      ((ElemExt.iff_of_isRingFormula hP N₁ _).mpr h)
  have hta₀ : ∀ r, t (a₀ r) ∈ R M := fun r ↦
    (hR M _).mpr (ht (hD.comp (.var r)) (ha₀ r))
  obtain ⟨f', hf'⟩ := exists_elementary_residue hD (R M) (hR M) (fun r ↦ t (a₀ r)) hta₀
    fun χ hχ ↦ ht (isRingFormula_residueRealize hD χ) (ha₀f χ hχ)
  have hφi : ∀ x : L, x ∈ W ↔ φ x ∈ R M := mem_iff_map_mem_of_forall_mem_iff p W (R M) hramW hen
    (Fact.out : p.Prime).ne_zero (hpR M) hW (hR M) φ
  refine ⟨M, φ, hφκ, W, R M, hW, hR M, ⟨‹_›, ‹_›⟩, ⟨‹_›, hhens M⟩, ⟨‹_›, hperf M⟩, ⟨hpW, hpR M⟩,
    ⟨hramW, hramR M⟩, ⟨he.symm.trans (heR M).symm, (heR M).trans_lt (he ▸ hen)⟩, ⟨hZW, hZR M⟩, hφi,
    f', fun x ↦ ?_⟩
  rw [hf', eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  let φ' : L →+* M := φ
  have h1 : (R M).valuation (φ' x - N.transHom M₂ (a x)) < 1 := by
    have h2 := (valueLE_iff (D := D) (hR M) _ _).mp (hφ x x.2 1)
    rw [pow_one] at h2
    exact h2.trans_lt (hpR M)
  have h2 : (R M).valuation (N.transHom M₂ (a x) - t (a₀ (IsLocalRing.residue W x))) < 1 := by
    rw [← valueLTOne_iff (D := D) (hR M)]
    let y : N := a x
    let z : N := M₀.transHom N₁ (a₀ (IsLocalRing.residue W x))
    have h3 : ValueLTOne D M₂ (M₂.hom (y - z)) :=
      (ElemExt.iff_of_isRingFormula (α := Unit) (P := fun F _ v ↦ ValueLTOne D F (v ()))
      (hD.valueLTOne (.var _)) M₂ fun _ ↦ y - z).mpr (hares x)
    have h4 : M₂.hom (y - z) = M₂.hom y - M₂.hom z := map_sub _ _ _
    rw [h4] at h3
    exact h3
  have h3 := Valuation.map_add_lt _ h1 h2
  rw [sub_add_sub_cancel] at h3
  exact h3

/-- **Standard result.** J. Derakhshan and A. Macintyre, Confluentes Math. 15 (2023), 137–147,
§3, proof of Theorem 1.1, pp. 141–143. Let `K ⊆ L` be Henselian valued fields of characteristic
zero with perfect residue fields of characteristic `p`, value groups `ℤ`-groups and the same
finite ramification index. If the extension of residue fields is elementary in the language of
rings, then so is `K ⊆ L`.

As there, the main tool is the embedding theorem of Ax–Kochen and Ershov for the coarse valuations,
of residue characteristic zero and with divisible value groups. But we don't use saturated models or
the structure of the core fields (J.-P. Serre, *Local fields*, Ch. II, Theorem 4, p. 37):

1. By induction on formulas, it is enough to embed `L` over `K` in an elementary extension `M` of
  `K` such that `L ⊆ M` satisfies the same hypotheses (`exists_elementaryEmbedding_of_forall`).
2. The residue field of `L` embeds over that of `K` in the residue field of an elementary extension
  of `K` (`exists_residue_extension`).
3. The embedding lifts modulo each power of `p`, by an elementary argument with Teichmüller
  representatives, and hence, by compactness, to a map `a` from `W` to an elementary extension that
  is a homomorphism modulo all powers of `p` (`exists_approximate_hom`).
4. The embedding theorem gives an embedding `L → M` that agrees with `a` modulo all powers of `p`
  (`Approximation.exists_ringHom`). -/
theorem exists_elementaryEmbedding_of_henselian (p : ℕ) [Fact p.Prime] {K L : Type} [Field K]
    [Field L] [CharZero K] [CharZero L] (V : ValuationSubring K) (W : ValuationSubring L)
    [HenselianLocalRing V] [HenselianLocalRing W] [PerfectField (IsLocalRing.ResidueField V)]
    [PerfectField (IsLocalRing.ResidueField W)]
    (hpV : V.valuation (p : K) < 1) (hpW : W.valuation (p : L) < 1)
    (hramV : {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}.Finite)
    (hramW : {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1}.Finite)
    (he : Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1} =
      Nat.card {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1})
    (hZV : IsPresburgerGroup V.ValueGroupˣ) (hZW : IsPresburgerGroup W.ValueGroupˣ)
    (i : K →+* L) (hi : ∀ x : K, x ∈ V ↔ i x ∈ W)
    (hres : ∃ f : IsLocalRing.ResidueField V ↪ₑ[Language.ring] IsLocalRing.ResidueField W,
      ∀ x : V, f (IsLocalRing.residue V x) = IsLocalRing.residue W ⟨i x, (hi x).mp x.2⟩) :
    ∃ f : K ↪ₑ[Language.ring] L, ∀ a, f a = i a := by
  set e := Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}
  have hpn : ¬ p ∣ p * (e + 1) + 1 := fun h ↦ (Fact.out : p.Prime).one_lt.ne'
    (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right p _)).mp h))
  have hen : e < p * (e + 1) + 1 := by nlinarith [(Fact.out : p.Prime).one_lt]
  refine exists_elementaryEmbedding_of_forall (IsHenselianPair p (p * (e + 1) + 1))
    (fun K L _ _ i h ↦ h.exists_extension) i ?_
  exact ⟨V, W, mem_iff_exists_one_add_mul_pow_eq_pow V p hpV hramV hen hpn,
    mem_iff_exists_one_add_mul_pow_eq_pow W p hpW hramW (he ▸ hen) hpn, ⟨‹_›, ‹_›⟩, ⟨‹_›, ‹_›⟩,
    ⟨‹_›, ‹_›⟩, ⟨hpV, hpW⟩, ⟨hramV, hramW⟩, ⟨he, he ▸ hen⟩, ⟨hZV, hZW⟩, hi, hres⟩

/-- **Standard result.** J. Derakhshan and A. Macintyre, *Model completeness for finitely
ramified Henselian fields valued in a `Z`-group and for pseudo-algebraically closed fields*,
Confluentes Math. 15 (2023), 137–147, Theorem 1.1, doi:10.5802/cml.96. Let `K` be a Henselian
valued field of characteristic zero with perfect residue field of characteristic `p`, finitely
ramified (finitely many values in `[|p|, 1)`), with value group a `ℤ`-group. If the theory of the
residue field is model complete in the language of rings, so is the theory of `K`: every ring
homomorphism between fields elementarily equivalent to `K` is elementary.

Searched Mathlib, openai/math and the other pinned dependencies for model completeness,
Ax–Kochen–Ershov, Derakhshan–Macintyre and Prestel–Roquette. -/
theorem modelComplete_of_henselian (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K]
    (V : ValuationSubring K) [HenselianLocalRing V]
    [PerfectField (IsLocalRing.ResidueField V)]
    (hp : V.valuation (p : K) < 1)
    (hram : {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}.Finite)
    (hZ : IsPresburgerGroup V.ValueGroupˣ)
    (hres : ∀ (A B : Type) [Field A] [Field B],
      (A ≅[Language.ring] IsLocalRing.ResidueField V) →
      (B ≅[Language.ring] IsLocalRing.ResidueField V) →
      ∀ i : A →+* B, ∃ f : A ↪ₑ[Language.ring] B, ∀ a, f a = i a)
    (A B : Type) [Field A] [Field B] (hA : A ≅[Language.ring] K) (hB : B ≅[Language.ring] K)
    (i : A →+* B) : ∃ f : A ↪ₑ[Language.ring] B, ∀ a, f a = i a := by
  set e := Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpn : ¬ p ∣ p * (e + 1) + 1 := fun h ↦ (Fact.out : p.Prime).one_lt.ne'
    (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right p _)).mp h))
  have hen : e < p * (e + 1) + 1 := by nlinarith [(Fact.out : p.Prime).one_lt]
  have hn := mem_iff_exists_one_add_mul_pow_eq_pow V p hp hram hen hpn
  obtain ⟨VA, hVA, _, _, _, hpA, hramA, heA, hZA, hresA⟩ :=
    exists_valuationSubring_of_elementarilyEquivalent p V hp hram hZ _ hn A hA
  obtain ⟨VB, hVB, _, _, _, hpB, hramB, heB, hZB, hresB⟩ :=
    exists_valuationSubring_of_elementarilyEquivalent p V hp hram hZ _ hn B hB
  have hi : ∀ x : A, x ∈ VA ↔ i x ∈ VB :=
    mem_iff_map_mem_of_forall_mem_iff p VA VB hramA (heA ▸ hen) hp0 hpB hVA hVB i
  let g : VA →+* VB := i.restrict VA VB fun x hx ↦ (hi x).mp hx
  have : IsLocalHom g := by
    refine ⟨fun a ha ↦ ?_⟩
    rw [ValuationSubring.valuation_eq_one_iff] at ha ⊢
    have ha0 : (a : A) ≠ 0 := by
      rintro h
      have : (g a : B) = 0 := by simp [g, h]
      rw [this, map_zero] at ha
      exact zero_ne_one ha
    refine le_antisymm (VA.valuation_le_one a) ?_
    have hinv : ((a : A))⁻¹ ∈ VA := by
      rw [hi, map_inv₀, ← VB.valuation_le_one_iff, map_inv₀]
      have hia : i a ≠ 0 := (map_ne_zero i).mpr ha0
      exact (inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hia))).mpr
        (by simpa [g] using ha.ge)
    have := (VA.valuation_le_one_iff _).mpr hinv
    rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr ha0))] at this
  obtain ⟨f, hf⟩ := hres _ _ hresA hresB (IsLocalRing.ResidueField.map g)
  exact exists_elementaryEmbedding_of_henselian p VA VB hpA hpB hramA hramB (heA.trans heB.symm)
    hZA hZB i hi ⟨f, fun x ↦ by rw [hf]; rfl⟩

end SectionConjecture.Standard
