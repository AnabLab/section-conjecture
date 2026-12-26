import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.LocalRing.Quotient
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Valuation rings of finite extensions of `ℚ_p` with finite `V / pV`

Let `E` be a finite extension of `ℚ_p` and `V` a valuation ring of `E` in which `p` is not a unit
and `V / pV` is finite, as for a p-valuation in the sense of Prestel–Roquette, *Formally p-adic
fields*, LNM 1050, p. 13. No continuity is assumed, but `V` is still the ring of integers of `E`,
so `V / pV` has `p ^ [E : ℚ_p]` elements (`natCard_quotient_eq_pow_finrank`).

The point is that `V ∩ ℚ_p` contains `ℤ_p` (`coe_mem_of_finite_quotient`). This is Kochen's
argument (Prestel–Roquette, §6): the maximal ideal of the finite local ring `V / pV` is
nilpotent and its residue field has some `q` elements, so for every `y` the value
`s / (p (1 + s ^ 2))`, where `s = (y ^ q - y) ^ k`, lies in `V` (`kochen_mem`); by Hensel's
lemma these values include `p ^ (k - 1) (1 + p a)` for every `a ∈ ℤ_p` (`exists_kochen_eq`).
Then `V` is the integral closure of `ℤ_p` in `E`, by uniqueness of the extension of the
valuation of the complete field `ℚ_p` (`TauCeti.finiteExtensionNormedField_norm_le_one_iff`).
-/

open IsLocalRing

namespace SectionConjecture.Standard

variable {K : Type*} [Field K]

section Comap

variable {L : Type*} [Field L] (f : K →+* L) (W : ValuationSubring L)

/-- The inclusion of `W.comap f` into `W`. -/
abbrev valuationSubringComapHom : W.comap f →+* W :=
  f.restrict (W.comap f) W fun _ h ↦ h

/-- For a field map `f : K → L` and `n ≠ 0` in `K`, the map `V / nV → W / nW` induced by
`V = W.comap f` is injective. -/
theorem injective_quotientMap_comap (n : ℕ) (hn : (n : K) ≠ 0) :
    Function.Injective (Ideal.quotientMap (I := Ideal.span {(n : W.comap f)})
      (Ideal.span {(n : W)}) (valuationSubringComapHom f W)
      (by rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
        map_natCast]; exact Ideal.mem_span_singleton_self _)) := by
  refine Ideal.quotientMap_injective' fun x hx ↦ ?_
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hx
  obtain ⟨y, hy⟩ := hx
  rw [Ideal.mem_span_singleton']
  have hy' : ((y * n : W) : L) = f x := congrArg Subtype.val hy
  push_cast at hy'
  refine ⟨⟨(x : K) / n, ?_⟩, ?_⟩
  · change f ((x : K) / n) ∈ W
    rw [map_div₀, map_natCast, ← hy']
    have hn' : (n : L) ≠ 0 := by simpa using (map_ne_zero f).2 hn
    simp [mul_div_cancel_right₀ _ hn']
  · ext
    push_cast
    exact div_mul_cancel₀ _ hn

/-- `V / nV` is finite for `V = W.comap f` when `W / nW` is. -/
theorem finite_quotient_comap (n : ℕ) (hn : (n : K) ≠ 0) [Finite (W ⧸ Ideal.span {(n : W)})] :
    Finite ((W.comap f) ⧸ Ideal.span {(n : W.comap f)}) :=
  Finite.of_injective _ (injective_quotientMap_comap f W n hn)

/-- `V / nV` is at most as large as `W / nW` for `V = W.comap f`. -/
theorem natCard_quotient_comap_le (n : ℕ) (hn : (n : K) ≠ 0)
    [Finite (W ⧸ Ideal.span {(n : W)})] :
    Nat.card ((W.comap f) ⧸ Ideal.span {(n : W.comap f)}) ≤
      Nat.card (W ⧸ Ideal.span {(n : W)}) :=
  Nat.card_le_card_of_injective _ (injective_quotientMap_comap f W n hn)

/-- If `n` is not a unit of `W`, it is not a unit of `W.comap f`. -/
theorem not_isUnit_natCast_comap (n : ℕ) (h : ¬ IsUnit (n : W)) :
    ¬ IsUnit (n : W.comap f) := fun hu ↦ h (by simpa using hu.map (valuationSubringComapHom f W))

end Comap

/-- If `R / πR` has `p ^ d` elements with `p` prime and `d > 0`, then it is finite and `π` is
not a unit. -/
theorem finite_and_not_isUnit_of_natCard_eq {A : Type*} [CommRing A] {π : A} {p d : ℕ}
    (hp : p.Prime) (hd : 0 < d) (h : Nat.card (A ⧸ Ideal.span {π}) = p ^ d) :
    Finite (A ⧸ Ideal.span {π}) ∧ ¬ IsUnit π := by
  have hpd : 1 < p ^ d := Nat.one_lt_pow hd.ne' hp.one_lt
  refine ⟨Nat.finite_of_card_ne_zero (by omega), fun hu ↦ ?_⟩
  rw [Ideal.span_singleton_eq_top.2 hu] at h
  have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.2 rfl
  have := Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩
  omega

section Kochen

variable (R : ValuationSubring K)

/-- If `R / πR` is finite for some `π` in the maximal ideal, the residue field of `R` is finite
with `q ≥ 2` elements, so `a ^ q - a` lies in the maximal ideal for every `a ∈ R`. -/
theorem exists_pow_sub_mem_maximalIdeal (π : R) (hπ : π ∈ maximalIdeal R)
    [Finite (R ⧸ Ideal.span {π})] :
    ∃ q, 2 ≤ q ∧ ∀ a : R, a ^ q - a ∈ maximalIdeal R := by
  have hle : Ideal.span {π} ≤ maximalIdeal R := by
    rwa [Ideal.span_le, Set.singleton_subset_iff]
  have : Finite (ResidueField R) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)
  let _ := Fintype.ofFinite (ResidueField R)
  refine ⟨Fintype.card (ResidueField R), Fintype.one_lt_card, fun a ↦ ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow]
  exact sub_eq_zero.2 (FiniteField.pow_card (residue R a))

/-- If `R / πR` is finite, the maximal ideal of `R / πR` is nilpotent: some power `a ^ k` of
every element of the maximal ideal of `R` is divisible by `π`. -/
theorem exists_pow_mem_span (π : R) [Finite (R ⧸ Ideal.span {π})] :
    ∃ k, ∀ a ∈ maximalIdeal R, a ^ k ∈ Ideal.span {π} := by
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R ⧸ Ideal.span {π})
  refine ⟨k, fun a ha ↦ ?_⟩
  have hmem : Ideal.Quotient.mk (Ideal.span {π}) a ∈
      (⊥ : Ideal (R ⧸ Ideal.span {π})).jacobson := by
    rw [Ideal.mem_jacobson_bot]
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), ← map_add]
    refine IsUnit.map _ ?_
    rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.mem_jacobson_bot] at ha
    exact ha b
  have := Ideal.pow_mem_pow hmem k
  rw [hk, Ideal.zero_eq_bot, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

/-- **Kochen's operator.** Under the conclusions of `exists_pow_sub_mem_maximalIdeal` and
`exists_pow_mem_span`, for every `y` the element `s / (π (1 + s ^ 2))` with `s = (y ^ q - y) ^ k`
lies in `R`: if `y ∈ R` then `π` divides `s`, and otherwise `π` divides `s⁻¹`. -/
theorem kochen_mem {π : K} (hπ : R.valuation π < 1) {q k : ℕ} (hq : 2 ≤ q)
    (hres : ∀ a ∈ R, R.valuation (a ^ q - a) < 1)
    (hk : ∀ a : K, R.valuation a < 1 → R.valuation a ^ k ≤ R.valuation π) (y : K) :
    (y ^ q - y) ^ k / (π * (1 + ((y ^ q - y) ^ k) ^ 2)) ∈ R := by
  set v := R.valuation
  rw [← R.valuation_le_one_iff]
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (hπ.trans_le (by simpa using hk π hπ)).false
  set s := (y ^ q - y) ^ k with hs
  rcases le_or_gt (v y) 1 with hy | hy
  · have ht : v (y ^ q - y) < 1 := hres y ((R.valuation_le_one_iff y).1 hy)
    have hsπ : v s ≤ v π := by rw [hs, map_pow]; exact hk _ ht
    have hs1 : v (s ^ 2) < 1 := by
      rw [map_pow]; exact pow_lt_one₀ zero_le (hsπ.trans_lt hπ) two_ne_zero
    rw [map_div₀, map_mul, v.map_one_add_of_lt hs1, mul_one]
    exact div_le_one_of_le₀ hsπ zero_le
  · have hy0 : v y ≠ 0 := (zero_lt_one.trans hy).ne'
    have hz : v y⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy
    have hzk : (v y ^ k)⁻¹ ≤ v π := by simpa [map_inv₀, inv_pow] using hk _ hz
    have hvt : v (y ^ q - y) = v y ^ q := by
      rw [v.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow]; exact lt_self_pow₀ hy (by omega)
    have hvs : v s = v y ^ (q * k) := by rw [hs, map_pow, hvt, pow_mul]
    have hs1 : 1 < v s := by rw [hvs]; exact one_lt_pow₀ hy (by positivity)
    have h1s : v (1 + s ^ 2) = v s ^ 2 := by
      rw [add_comm, v.map_add_eq_of_lt_left, map_pow]
      rw [map_one, map_pow]; exact one_lt_pow₀ hs1 two_ne_zero
    have hvs0 : 0 < v s := zero_lt_one.trans hs1
    have hone : 1 ≤ v π * v s := by
      calc (1 : R.ValueGroup) = (v y ^ k)⁻¹ * v y ^ k :=
            (inv_mul_cancel₀ (pow_ne_zero _ hy0)).symm
        _ ≤ v π * v y ^ k := mul_le_mul_left hzk _
        _ ≤ v π * v s := by
          rw [hvs]
          exact mul_le_mul_right (pow_le_pow_right₀ hy.le (Nat.le_mul_of_pos_left k (by omega))) _
    have hπ0 : 0 < v π := zero_lt_iff.2 fun h ↦ by simp [h] at hone
    rw [map_div₀, map_mul, h1s, div_le_one₀ (mul_pos hπ0 (pow_pos hvs0 2))]
    calc v s = 1 * v s := (one_mul _).symm
      _ ≤ (v π * v s) * v s := mul_le_mul_left hone _
      _ = v π * v s ^ 2 := by rw [mul_assoc, ← sq]

end Kochen


section Padic

variable {p : ℕ} [hp : Fact p.Prime]

open Polynomial in
/-- The `p`-adic input to Kochen's argument: for `q ≥ 2` and `k` prime to `p`, the operator of
`kochen_mem` takes the value `p ^ (k - 1) * (1 + p * a)` at some `y ∈ ℤ_p`. By Hensel's lemma,
take `w ≡ 1` with `w ^ k = (1 + p a) (1 + p ^ (2k) w ^ (2k))`, then `y ≡ 0` with
`y ^ q - y = p w`. -/
theorem exists_kochen_eq (q k : ℕ) (hq : 2 ≤ q) (hk : ¬ p ∣ k) (a : ℤ_[p]) :
    ∃ y : ℤ_[p], (((y : ℚ_[p]) ^ q - y) ^ k / (p * (1 + (((y : ℚ_[p]) ^ q - y) ^ k) ^ 2))) =
      (p : ℚ_[p]) ^ (k - 1) * (1 + p * a) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero p)
  have hpk : ‖(k : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hk)
  -- the unit `w` with `w ^ k = (1 + p a) (1 + p ^ (2k) w ^ (2k))`
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], c = 1 + p * a := ⟨_, rfl⟩
  have hp2k : (p : ℤ_[p]) ^ (2 * k) = p * p ^ (2 * k - 1) := by
    rw [← pow_succ']; congr 1; omega
  let F : ℤ_[p][X] := X ^ k - C c - C (c * (p : ℤ_[p]) ^ (2 * k)) * X ^ (2 * k)
  have hF1 : F.aeval (1 : ℤ_[p]) = p * (-(a + (p : ℤ_[p]) ^ (2 * k - 1) * c)) := by
    simp only [F, map_sub, map_mul, map_pow, aeval_X, aeval_C, one_pow, mul_one,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [hp2k]
    linear_combination (-1 : ℤ_[p]) * hc
  have hF'1 : (derivative F).aeval (1 : ℤ_[p]) =
      k + p * (-(2 * k * (p : ℤ_[p]) ^ (2 * k - 1) * c)) := by
    simp only [F, derivative_sub, derivative_C, derivative_X_pow, derivative_C_mul_X_pow,
      sub_zero]
    simp only [map_sub, map_mul, map_pow, map_natCast, aeval_X, aeval_C, one_pow, mul_one,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [hp2k]
    push_cast
    ring
  have hunit : ∀ x : ℤ_[p], ‖(k : ℤ_[p]) + p * x‖ = 1 := by
    intro x
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h ↦ ?_)
    rw [PadicInt.norm_lt_one_iff_dvd, dvd_add_left (dvd_mul_right _ _),
      ← PadicInt.norm_lt_one_iff_dvd, hpk] at h
    exact lt_irrefl _ h
  obtain ⟨w, hw, -⟩ := hensels_lemma (F := F) (a := 1) (by
    rw [hF'1, hunit, one_pow, hF1, PadicInt.norm_lt_one_iff_dvd]
    exact dvd_mul_right _ _)
  have hw' : w ^ k = (1 + p * a) * (1 + (p : ℤ_[p]) ^ (2 * k) * w ^ (2 * k)) := by
    simp only [F, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply] at hw
    rw [← hc]
    linear_combination hw
  -- the root `y` of `y ^ q - y = p w`
  let G : ℤ_[p][X] := X ^ q - X - C ((p : ℤ_[p]) * w)
  have hG0 : G.aeval (0 : ℤ_[p]) = p * (-w) := by
    simp [G, zero_pow (by omega : q ≠ 0)]
  have hG'0 : (derivative G).aeval (0 : ℤ_[p]) = -1 := by
    simp [G, derivative_X_pow, zero_pow (by omega : q - 1 ≠ 0)]
  obtain ⟨y, hy, -⟩ := hensels_lemma (F := G) (a := 0) (by
    rw [hG'0, norm_neg, norm_one, one_pow, hG0, PadicInt.norm_lt_one_iff_dvd]
    exact dvd_mul_right _ _)
  have hy' : y ^ q - y = p * w := by
    simp only [G, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at hy
    linear_combination hy
  refine ⟨y, ?_⟩
  have hy'' : ((y : ℚ_[p]) ^ q - y) = p * w := by
    exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hy'
  have hw'' : (w : ℚ_[p]) ^ k = (1 + p * a) * (1 + (p : ℚ_[p]) ^ (2 * k) * w ^ (2 * k)) := by
    exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hw'
  have hden : (1 + (p : ℚ_[p]) ^ (2 * k) * w ^ (2 * k)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hw''
    have hw0 : (w : ℚ_[p]) = 0 := pow_eq_zero_iff hk0 |>.1 hw''
    simp [hw0, zero_pow (by omega : 2 * k ≠ 0)] at h0
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e2 : (((p : ℚ_[p]) * w) ^ k) ^ 2 = (p : ℚ_[p]) ^ (2 * k) * w ^ (2 * k) := by ring
  have e1 : ((p : ℚ_[p]) * w) ^ k =
      p * ((p : ℚ_[p]) ^ (k - 1) * ((1 + p * a) * (1 + (p : ℚ_[p]) ^ (2 * k) * w ^ (2 * k)))) := by
    rw [mul_pow, hw'', show (p : ℚ_[p]) ^ k = p * p ^ (k - 1) by
      rw [← pow_succ']; congr 1; omega]
    ring
  rw [hy'', e2, e1]
  field_simp

/-- **Kochen's argument.** A valuation ring `R` of `ℚ_p` in which `p` is not a unit and
`R / pR` is finite contains `ℤ_p`. Compare Prestel–Roquette, *Formally p-adic fields*, LNM 1050,
§6. -/
theorem coe_mem_of_finite_quotient (R : ValuationSubring ℚ_[p]) (hpR : ¬ IsUnit (p : R))
    [Finite (R ⧸ Ideal.span {(p : R)})] (x : ℤ_[p]) : (x : ℚ_[p]) ∈ R := by
  have hπ : (p : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 hpR
  obtain ⟨q, hq, hq'⟩ := exists_pow_sub_mem_maximalIdeal R _ hπ
  obtain ⟨k₀, hk₀⟩ := exists_pow_mem_span R (p : R)
  set v := R.valuation
  have hvp : v p < 1 := by simpa using (R.valuation_lt_one_iff (p : R)).1 hπ
  have hres : ∀ a ∈ R, v (a ^ q - a) < 1 := fun a ha ↦ by
    simpa using (R.valuation_lt_one_iff (⟨a, ha⟩ ^ q - ⟨a, ha⟩)).1 (hq' ⟨a, ha⟩)
  have hk : ∀ a : ℚ_[p], v a < 1 → v a ^ (k₀ * p + 1) ≤ v p := by
    intro a ha
    have haR : a ∈ R := (R.valuation_le_one_iff a).1 ha.le
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
      (hk₀ ⟨a, haR⟩ ((R.valuation_lt_one_iff ⟨a, haR⟩).2 ha))
    have hc' : (c : ℚ_[p]) * p = a ^ k₀ := by simpa using congrArg Subtype.val hc
    calc v a ^ (k₀ * p + 1) ≤ v a ^ k₀ :=
          pow_le_pow_right_of_le_one' ha.le (by nlinarith [hp.out.pos])
      _ = v c * v p := by rw [← map_pow, ← hc', map_mul]
      _ ≤ v p := mul_le_of_le_one_left zero_le ((R.valuation_le_one_iff _).2 c.2)
  have hndvd : ¬ p ∣ k₀ * p + 1 := fun h ↦
    hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_left p k₀)).1 h))
  have hpk : ∀ a : ℤ_[p], (p : ℚ_[p]) ^ (k₀ * p + 1) * a ∈ R := by
    intro a
    obtain ⟨y, hy⟩ := exists_kochen_eq q (k₀ * p + 1) hq hndvd a
    have h1 := kochen_mem R hvp hq hres hk y
    rw [hy] at h1
    have h2 : (p : ℚ_[p]) ^ (k₀ * p + 1 - 1) ∈ R := pow_mem (natCast_mem R p) _
    convert sub_mem h1 h2 using 1
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec (k₀ * p + 1) x)
  have hx : (x : ℚ_[p]) = (x.appr (k₀ * p + 1) : ℕ) + (p : ℚ_[p]) ^ (k₀ * p + 1) * b := by
    have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hb
    push_cast at this
    linear_combination -this
  rw [hx]
  exact add_mem (natCast_mem R _) (hpk b)

open ValuativeRel in
/-- `ℤ_[p]` is a ring of integers of `ℚ_[p]` for its valuative relation. -/
theorem valuation_integers_padicInt : (valuation ℚ_[p]).Integers ℤ_[p] where
  hom_inj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  map_le_one x := by
    rw [← Valuation.mem_integer_iff, Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]
    exact x.2
  exists_of_le_one r hr := by
    rw [← Valuation.mem_integer_iff, Padic.integerRing_eq_subring, PadicInt.mem_subring_iff] at hr
    exact ⟨⟨r, hr⟩, rfl⟩

section Extension

variable (E : Type*) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]

open ValuativeRel in
/-- A valuation ring of a finite extension `E` of `ℚ_p` that meets `ℚ_p` in `ℤ_p` is the
integral closure of `ℤ_p` in `E`. -/
theorem mem_iff_isIntegral [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]
    (V : ValuationSubring E) (hV : ∀ x : ℚ_[p], algebraMap ℚ_[p] E x ∈ V ↔ ‖x‖ ≤ 1) (x : E) :
    x ∈ V ↔ IsIntegral ℤ_[p] x := by
  let : ValuativeRel E := ValuativeRel.ofValuation V.valuation
  have hle (y : ℚ_[p]) : V.valuation (algebraMap ℚ_[p] E y) ≤ 1 ↔ valuation ℚ_[p] y ≤ 1 := by
    rw [V.valuation_le_one_iff, hV, ← Valuation.mem_integer_iff, Padic.integerRing_eq_subring,
      PadicInt.mem_subring_iff]
  have heq : (V.valuation.comap (algebraMap ℚ_[p] E)).IsEquiv (valuation ℚ_[p]) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {y} ↦ hle y
  have : ValuativeExtension ℚ_[p] E :=
    ⟨fun a b ↦ (heq a b).trans ((valuation ℚ_[p]).vle_iff_le).symm⟩
  rw [Valuation.Integers.isIntegral_iff_valuation_le_one valuation_integers_padicInt x]
  have := Valuation.Compatible.ofValuation V.valuation
  rw [← map_one (valuation E), ← (valuation E).vle_iff_le, V.valuation.vle_iff_le, map_one,
    V.valuation_le_one_iff]

/-- The integral closure `S` of `ℤ_p` in a finite extension `E` of `ℚ_p` has
`S / pS` of cardinality `p ^ [E : ℚ_p]`. -/
theorem natCard_quotient_integralClosure [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E] :
    Nat.card (integralClosure ℤ_[p] E ⧸ Ideal.span {(p : integralClosure ℤ_[p] E)}) =
      p ^ Module.finrank ℚ_[p] E := by
  set S := integralClosure ℤ_[p] E
  have : Module.IsTorsionFree ℤ_[p] E := .trans_faithfulSMul ℤ_[p] ℚ_[p] E
  have : Module.Free ℤ_[p] S := IsIntegralClosure.module_free ℤ_[p] ℚ_[p] E S
  have : Module.Finite ℤ_[p] S := IsIntegralClosure.finite ℤ_[p] ℚ_[p] E S
  have hrank := IsIntegralClosure.rank ℤ_[p] ℚ_[p] E S
  have hmap : Ideal.map (algebraMap ℤ_[p] S) (maximalIdeal ℤ_[p]) = Ideal.span {(p : S)} := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  let := Ideal.Quotient.field (maximalIdeal ℤ_[p])
  have : Module.Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p])
      (S ⧸ Ideal.map (algebraMap ℤ_[p] S) (maximalIdeal ℤ_[p])) :=
    Module.Finite.of_restrictScalars_finite ℤ_[p] _ _
  have hres : Nat.card (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) = p := by
    exact (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod p)
  rw [← hmap, Module.natCard_eq_pow_finrank (K := ℤ_[p] ⧸ maximalIdeal ℤ_[p]),
    IsLocalRing.finrank_quotient_map, hrank, hres]

/-- A valuation ring `V` of an extension `E` of `ℚ_p` in which `p` is not a unit and such that
`V / pV` is finite meets `ℚ_p` in `ℤ_p`. -/
theorem algebraMap_mem_iff_norm_le_one {E : Type*} [Field E] [Algebra ℚ_[p] E]
    (V : ValuationSubring E) (hpV : ¬ IsUnit (p : V))
    [Finite (V ⧸ Ideal.span {(p : V)})] (x : ℚ_[p]) : algebraMap ℚ_[p] E x ∈ V ↔ ‖x‖ ≤ 1 := by
  set R := V.comap (algebraMap ℚ_[p] E)
  have hR : ¬ IsUnit (p : R) := not_isUnit_natCast_comap _ V p hpV
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have : Finite (R ⧸ Ideal.span {(p : R)}) := finite_quotient_comap _ V p hp0
  refine ⟨fun hx ↦ ?_, fun hx ↦ coe_mem_of_finite_quotient R hR ⟨x, hx⟩⟩
  by_contra h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hinv : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (not_le.1 h)
  obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨x⁻¹, hinv.le⟩).1 hinv
  have hu' : x⁻¹ = p * u := by simpa using congrArg ((↑) : ℤ_[p] → ℚ_[p]) hu
  have huR : (u : ℚ_[p]) ∈ R := coe_mem_of_finite_quotient R hR u
  refine hR (IsUnit.of_mul_eq_one (⟨u, huR⟩ * ⟨x, hx⟩) ?_)
  ext
  push_cast
  rw [← mul_assoc, ← hu', inv_mul_cancel₀ hx0]

/-- **The p-rank of a valuation ring of a finite extension of `ℚ_p`.** If `V` is a valuation
ring of a finite extension `E` of `ℚ_p` in which `p` is not a unit and `V / pV` is finite, then
`V / pV` has `p ^ [E : ℚ_p]` elements. -/
theorem natCard_quotient_eq_pow_finrank (V : ValuationSubring E) (hpV : ¬ IsUnit (p : V))
    [Finite (V ⧸ Ideal.span {(p : V)})] :
    Nat.card (V ⧸ Ideal.span {(p : V)}) = p ^ Module.finrank ℚ_[p] E := by
  let : Algebra ℤ_[p] E := ((algebraMap ℚ_[p] E).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] E := IsScalarTower.of_algebraMap_eq' rfl
  have hV := algebraMap_mem_iff_norm_le_one V hpV
  have hVS : V.toSubring = (integralClosure ℤ_[p] E).toSubring := by
    ext x
    exact mem_iff_isIntegral E V hV x
  let e : V ≃+* integralClosure ℤ_[p] E := RingEquiv.subringCongr hVS
  rw [← natCard_quotient_integralClosure E]
  refine Nat.card_congr (Ideal.quotientEquiv _ _ e ?_).toEquiv
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

end Extension

end Padic

end SectionConjecture.Standard
