import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Coprime.Lemmas
import SectionConjecture.Phase2.CoverTransfer
import SectionConjecture.Phase2.InertiaIndex
import SectionConjecture.Standard.AlgebraicEmbedding

/-!
# Roots of values at a point of tame local degree

This is the passage from one divisibility of a local degree to roots of all
base values in §4 of *The p-adic section conjecture* (6 October 2026),
`lem:stable-edge-root` and `lem:annular-unit`.

Cauchy's theorem supplies a cyclic action. Its trace and norm detect a
nontrivial class of values of the specified prime order. At rational rank one
over the constant values this implies divisibility for all base values.
Finally, pass to a Galois closure to treat all prolongations at once.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2

open _root_.ValuationSubring
open scoped Pointwise

/-- A prime dividing the size of the local decomposition group gives an automorphism
of that prime order preserving the values on the upper field. This extracts the
local cyclic action for §4, `lem:stable-edge-root` of *The p-adic section conjecture*
(6 October 2026). -/
theorem exists_order_prime_of_local_degree {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [FiniteDimensional K L] [Algebra L M] (V : ValuationSubring M) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hd : ℓ ∣ Nat.card ((V.comap (algebraMap L M)).decompositionSubgroup K)) :
    ∃ σ : L ≃ₐ[K] L, σ ^ ℓ = 1 ∧ σ ≠ 1 ∧
      ∀ a : L, V.valuation (algebraMap L M (σ a)) = V.valuation (algebraMap L M a) := by
  let W := V.comap (algebraMap L M)
  let D := W.decompositionSubgroup K
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card' (G := D) ℓ (hp := ⟨hℓ⟩) hd
  have hpres (γ : D) (x : L) (hx : x ∈ W) : γ.val x ∈ W := by
    have he := smul_mem_pointwise_smul_iff (g := γ.val) (S := W) (x := x)
    rw [MulAction.mem_stabilizer_iff.mp γ.property] at he
    exact he.mpr hx
  refine ⟨τ.val, ?_, ?_, fun a => ?_⟩
  · exact congrArg Subtype.val (hτ ▸ pow_orderOf_eq_one τ : τ ^ ℓ = 1)
  · intro h
    exact hℓ.ne_one (hτ.symm.trans (orderOf_eq_one_iff.mpr (Subtype.ext h)))
  · exact (Standard.valuation_map_eq_iff (algebraMap L M) V (τ.val a) a).mpr
      (Standard.valuation_apply_eq τ.val (hpres τ) (hpres τ⁻¹) a)

/-- At the irrational level in §4 of *The p-adic section conjecture* (6 October 2026),
`lem:stable-edge-root`, a nontrivial automorphism of tame order preserving the valuation
forces a value absent from its fixed field, provided constants represent all unit residues. -/
theorem exists_moved_value {K L : Type} [Field K] [Field L] [Algebra K L]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (σ : L ≃ₐ[K] L)
    {ℓ : ℕ} (hσ : σ ^ ℓ = 1) (hne : σ ≠ 1) (hℓ : v (ℓ : L) = 1)
    (hv : ∀ a : L, v (σ a) = v a)
    (hc : ∀ a : L, v a = 1 → ∃ c : K, v (algebraMap K L c - a) < 1) :
    ∃ y : L, y ≠ 0 ∧ ∀ b : L, σ b = b → v y ≠ v b := by
  obtain ⟨x, hx⟩ : ∃ x : L, σ x ≠ x := by
    by_contra! h
    exact hne (AlgEquiv.ext h)
  let y := σ x - x
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  refine ⟨y, hy, fun b hb he ↦ ?_⟩
  let u := y / b
  have hbv : v b ≠ 0 := he ▸ v.ne_zero_iff.mpr hy
  have hu : v u = 1 := by
    change v (y / b) = 1
    rw [map_div₀, he, div_self hbv]
  obtain ⟨c, hcu⟩ := hc u hu
  have hcv : v (algebraMap K L c) = 1 :=
    (v.map_eq_of_sub_lt (hcu.trans_le hu.ge)).trans hu
  have hbpow (i : ℕ) : (σ ^ i) b = b := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hb, ih]
  have hvpow (i : ℕ) (a : L) : v ((σ ^ i) a) = v a := by
    induction i generalizing a with
    | zero => simp
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, ih, hv]
  have hsum : ∑ i ∈ Finset.range ℓ, (σ ^ i) u = 0 := by
    have hterm (i : ℕ) : (σ ^ i) u = ((σ ^ (i + 1)) x - (σ ^ i) x) * b⁻¹ := by
      change (σ ^ i) ((σ x - x) / b) = _
      rw [map_div₀, hbpow, map_sub, pow_succ, AlgEquiv.mul_apply, div_eq_mul_inv]
    simp only [hterm, ← Finset.sum_mul, Finset.sum_range_sub (fun i ↦ (σ ^ i) x),
      hσ, pow_zero, sub_self, zero_mul]
  have hclose (i : ℕ) : v (algebraMap K L c - (σ ^ i) u) < 1 := by
    rwa [← (σ ^ i).commutes c, ← map_sub, hvpow]
  have hlt : v (∑ i ∈ Finset.range ℓ, (algebraMap K L c - (σ ^ i) u)) < 1 :=
    v.map_sum_lt one_ne_zero fun i _ ↦ hclose i
  rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, map_mul, hℓ, hcv, mul_one] at hlt
  exact lt_irrefl _ hlt

/-- A relation between two nonzero values up to a constant value can be normalized to
coprime integer exponents. This is the Bézout step for the monomial values at an irrational
level in §4 of *The p-adic section conjecture* (6 October 2026), `lem:annular-unit` and
`lem:stable-edge-root`. -/
theorem exists_coprime_value_relation {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ] (v : K →*₀ Γ) {a g : Γ}
    (ha : a ≠ 0) (hg : g ≠ 0)
    (h : ∃ (i j : ℤ) (c : K), i ≠ 0 ∧ a ^ i = g ^ j * v c) :
    ∃ (i j : ℤ) (c : K), IsCoprime i j ∧ c ≠ 0 ∧ a ^ i = g ^ j * v c := by
  obtain ⟨i, j, c, hi, he⟩ := h
  have hn := Int.gcd_pos_of_ne_zero_left j hi
  obtain ⟨i', j', hij, hi', hj'⟩ := Int.exists_gcd_one hn
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  have hc : c ≠ 0 := by
    have hcval : v c = a ^ i / g ^ j :=
      (eq_div_iff (zpow_ne_zero j hg)).mpr (by rw [mul_comm, ← he])
    intro hzero
    rw [hzero, map_zero] at hcval
    exact div_ne_zero (zpow_ne_zero i ha) (zpow_ne_zero j hg) hcval.symm
  have hd0 : d ≠ 0 := by
    intro hzero
    exact hc (by simpa only [hzero, zero_pow hn.ne'] using hd.symm)
  refine ⟨i', j', d, Int.isCoprime_iff_gcd_eq_one.mpr hij, hd0,
    (pow_left_inj₀ zero_le zero_le hn.ne').mp ?_⟩
  rw [mul_pow, ← map_pow, hd, ← zpow_natCast (a ^ i'), ← zpow_natCast (g ^ j'),
    ← zpow_mul, ← zpow_mul, ← hi', ← hj']
  exact he

section Values

variable {C K L : Type} {Γ : Type*} [Field C] [IsAlgClosed C] [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ]

private theorem coprime_relation_of_generator (v : C →*₀ Γ)
    {t a y : Γ} (ha : a ≠ 0) (hy : y ≠ 0)
    (hya : ∀ c : C, y ≠ v c)
    (haa : ∃ n : ℕ, 0 < n ∧ ∃ (j : ℤ) (c : C), a ^ n = t ^ j * v c)
    (hyy : ∃ n : ℕ, 0 < n ∧ ∃ (j : ℤ) (c : C), y ^ n = t ^ j * v c) :
    ∃ (i j : ℤ) (c : C), IsCoprime i j ∧ c ≠ 0 ∧ a ^ i = y ^ j * v c := by
  obtain ⟨m, hm, i, b, hb⟩ := haa
  obtain ⟨n, hn, j, c, hc⟩ := hyy
  have hj : j ≠ 0 := by
    rintro rfl
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hn
    apply hya d
    apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
    rw [← map_pow, hd, hc, zpow_zero, one_mul]
  have hcv : v c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc
    exact pow_ne_zero _ hy hc
  refine exists_coprime_value_relation v ha hy
    ⟨(m : ℤ) * j, (n : ℤ) * i, b ^ j / c ^ i, mul_ne_zero (by exact_mod_cast hm.ne') hj, ?_⟩
  rw [zpow_mul, zpow_mul y, zpow_natCast, zpow_natCast, hb, hc,
    mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm j i, map_div₀, map_zpow₀, map_zpow₀,
    mul_assoc, mul_div_cancel₀ _ (zpow_ne_zero _ hcv)]

private theorem exists_fixed_of_pow {v : Valuation L Γ} {σ : L ≃ₐ[K] L} {ℓ : ℕ}
    (hσ : σ ^ ℓ = 1) (hv : ∀ a : L, v (σ a) = v a) {y : L} (hy : y ≠ 0) :
    ∃ b : L, σ b = b ∧ v b = v y ^ ℓ := by
  let f (i : ℕ) := (σ ^ i) y
  have hf (i : ℕ) : σ (f i) = f (i + 1) := by
    simp only [f, pow_succ', AlgEquiv.mul_apply]
  refine ⟨∏ i ∈ Finset.range ℓ, f i, ?_, ?_⟩
  · rw [map_prod]
    simp only [hf]
    have h := Finset.prod_range_succ' f ℓ
    rw [Finset.prod_range_succ, show f ℓ = f 0 by unfold f; rw [hσ, pow_zero]] at h
    exact mul_right_cancel₀ (show f 0 ≠ 0 by simpa [f] using hy) h.symm
  · have hh (i : ℕ) : v (f i) = v y := by
      induction i with
      | zero => simp [f]
      | succ i ih => rw [← hf, hv, ih]
    simp only [map_prod, hh, Finset.prod_const, Finset.card_range]

private theorem dvd_of_fixed_value {v : Valuation L Γ} {σ : L ≃ₐ[K] L} {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hσ : σ ^ ℓ = 1) (hv : ∀ a : L, v (σ a) = v a) {y : L}
    (hy : y ≠ 0) (hyn : ∀ b : L, σ b = b → v y ≠ v b)
    {j : ℤ} {b : L} (hb : σ b = b) (hbv : v y ^ j = v b) : (ℓ : ℤ) ∣ j := by
  by_contra h
  have hcop : IsCoprime (ℓ : ℤ) j := Int.isCoprime_iff_gcd_eq_one.mpr (by
    rw [Int.gcd_def, Int.natAbs_natCast]
    exact (hℓ.coprime_iff_not_dvd.mpr fun h' ↦ h (Int.natCast_dvd.mpr h')).gcd_eq_one)
  obtain ⟨r, s, hrs⟩ := hcop
  obtain ⟨c, hc, hcv⟩ := exists_fixed_of_pow hσ hv hy
  apply hyn (c ^ r * b ^ s) (by rw [map_mul, map_zpow₀, map_zpow₀, hc, hb])
  rw [map_mul, map_zpow₀, map_zpow₀, hcv, ← hbv, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ (v.ne_zero_iff.mpr hy), mul_comm _ r, mul_comm _ s, hrs, zpow_one]

private theorem root_of_coprime_relation {v : Valuation L Γ} {ℓ : ℕ}
    {i j : ℤ} (hij : IsCoprime i j) (hj : (ℓ : ℤ) ∣ j)
    {a y c : L} (ha : a ≠ 0) (he : v a ^ i = v y ^ j * v c ^ ℓ) :
    ∃ b : L, v b ^ ℓ = v a := by
  obtain ⟨d, rfl⟩ := hj
  obtain ⟨r, s, hrs⟩ := hij
  refine ⟨(y ^ d * c) ^ r * (a ^ d) ^ s, ?_⟩
  have h₁ (x : Γ) (u : ℤ) : (x ^ u) ^ ℓ = (x ^ ℓ) ^ u := by
    rw [← zpow_natCast, ← zpow_natCast x, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, h₁, h₁ _ s, map_mul, mul_pow, map_zpow₀,
    map_zpow₀, h₁, h₁, ← zpow_natCast (v y), ← zpow_natCast (v a), ← zpow_mul, ← he,
    ← zpow_mul (v a) (ℓ : ℤ), ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ (v.ne_zero_iff.mpr ha), mul_comm i r, mul_comm _ s, hrs, zpow_one]

/-- A tame automorphism of prime order forces divisibility of all base values
at a point with constant residue field and rational rank one over the constants.
This is the value-group step of §4, `lem:stable-edge-root`, of *The p-adic
section conjecture*. The trace detects a new value, and the product over the
orbit shows that its order modulo fixed values is the given prime. -/
theorem exists_value_root_of_local_action (ι : C →+* K) (v : Valuation L Γ)
    (σ : L ≃ₐ[K] L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hσ : σ ^ ℓ = 1) (hne : σ ≠ 1)
    (hunit : v (ℓ : L) = 1) (hv : ∀ a : L, v (σ a) = v a)
    (hc : ∀ a : L, v a = 1 → ∃ c : K, v (algebraMap K L c - a) < 1)
    (t : Γ) (hgen : ∀ a : L, a ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ (j : ℤ) (c : C),
      v a ^ n = t ^ j * v (algebraMap K L (ι c))) (a : K) :
    ∃ b : L, v b ^ ℓ = v (algebraMap K L a) := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero, map_zero, map_zero, zero_pow hℓ.ne_zero]⟩
  have ha0 := (_root_.map_ne_zero (algebraMap K L)).mpr ha
  obtain ⟨y, hy, hyn⟩ := exists_moved_value v σ hσ hne hunit hv hc
  let w := v.comap ((algebraMap K L).comp ι)
  obtain ⟨i, j, c, hij, hc0, he⟩ := coprime_relation_of_generator w.toMonoidWithZeroHom
    (v.ne_zero_iff.mpr ha0) (v.ne_zero_iff.mpr hy)
    (fun c ↦ hyn _ (σ.commutes (ι c))) (hgen _ ha0) (hgen _ hy)
  change v (algebraMap K L a) ^ i = v y ^ j * v (algebraMap K L (ι c)) at he
  have hj : (ℓ : ℤ) ∣ j := by
    refine dvd_of_fixed_value hℓ hσ hv hy hyn (b := algebraMap K L (a ^ i / ι c))
      (σ.commutes _) ?_
    have hcv := v.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K L)).mpr
      ((_root_.map_ne_zero ι).mpr hc0))
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, he, mul_div_cancel_right₀ _ hcv]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hℓ.pos
  exact root_of_coprime_relation hij hj ha0 (c := algebraMap K L (ι d)) (y := y) (by
    rw [← map_pow, ← map_pow, ← map_pow, hd, he])

end Values

variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero k]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- A finite cover with unchanged horizontal value groups and roots of all base values
at one prolongation can be enlarged to supply those roots at every prolongation of the
same point. This is the Galois propagation step of §4, `lem:stable-edge-root`, of
*The p-adic section conjecture*. -/
theorem exists_galois_root_over_point (hF : IsCurveFunctionField k F)
    {U : ValuationSubring (Ω F)} {ℓ : ℕ} (Y : IntermediateField K₀ (Ω F))
    (hY : FiniteDimensional K₀ Y)
    (het : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ Y, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    (hroot : ∀ a : K₀, ∃ y ∈ Y, U.valuation y ^ ℓ = U.valuation (a : Ω F)) :
    ∃ Z : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Z ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ Z, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
      ∀ V : ValuationSubring (Ω F), U.comap (algebraMap K₀ (Ω F)) =
        V.comap (algebraMap K₀ (Ω F)) →
          ∀ a : K₀, ∃ y ∈ Z, V.valuation y ^ ℓ = V.valuation (a : Ω F) := by
  let := hY
  have hfix := inertia_pow_fixes_of_index hF (D := Y) (n := 1) fun P V hV y hy => by
    simpa only [pow_one] using het P V hV y hy
  obtain ⟨Z, hYZ, hZ, hgal, hZfix⟩ := exists_galois_fixed_by_inertia_powers Y 1 hfix
  let := hZ
  let := hgal
  refine ⟨Z, hZ, ?_, ?_⟩
  · intro P V hV y hy
    simpa only [pow_one] using horizontal_index_of_inertia_pow_fixes hF hZfix P V hV y hy
  · intro V hUV a
    let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have hbase : (algebraMap F (Ω F)).fieldRange ≤ (K₀).toSubfield := by
      rintro _ ⟨b, rfl⟩
      exact (K₀).algebraMap_mem b
    have hagree (x : Ω F) (hx : x ∈ (K₀).toSubfield) : x ∈ U ↔ x ∈ V := by
      let xK : K₀ := ⟨x, hx⟩
      change xK ∈ U.comap (algebraMap K₀ (Ω F)) ↔ xK ∈ V.comap (algebraMap K₀ (Ω F))
      rw [hUV]
    obtain ⟨τ, hτK, hτ⟩ := exists_smul_eq_of_agree_on_subfield (K₀).toSubfield hbase U V hagree
    let σ : (Ω F) ≃ₐ[K₀] (Ω F) := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv)
      fun b => hτK (b : Ω F) b.property
    have hequiv : U.valuation.IsEquiv (V.valuation.comap (σ : Ω F →+* Ω F)) := by
      apply Valuation.isEquiv_of_val_le_one
      intro x
      change U.valuation x ≤ 1 ↔ V.valuation (τ x) ≤ 1
      rw [U.valuation_le_one_iff, V.valuation_le_one_iff, ← hτ,
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      simp only [AlgEquiv.smul_def, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    obtain ⟨y, hy, hv⟩ := hroot a
    let yZ : Z := ⟨y, hYZ hy⟩
    have hyσ : σ y ∈ Z := by
      rw [← σ.restrictNormal_apply Z yZ]
      exact (σ.restrictNormal Z yZ).property
    refine ⟨σ y, hyσ, ?_⟩
    have hpow : U.valuation (y ^ ℓ) = U.valuation (a : Ω F) := by
      simpa only [map_pow] using hv
    have h := hequiv.eq_iff.mp hpow
    change V.valuation (σ (y ^ ℓ)) = V.valuation (σ (a : Ω F)) at h
    simpa only [map_pow, show σ (a : Ω F) = (a : Ω F) from σ.commutes a] using h

end SectionConjecture.Phase2
