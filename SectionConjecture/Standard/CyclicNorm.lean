import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.IsGaloisGroup.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# Norms of a cyclic extension of constants, modulo a valuation ring

A group `G` acts on a field `X`, and `ω ∈ X` is an element whose powers contain its conjugates.
Let `X₀` be the fixed field of `G` and suppose that `X₀(ω)/X₀` is cyclic of prime degree `ℓ` or
trivial. `IsNormAt G ω ℓ u` says that `u` is a norm from `X₀(ω)`, when the degree is `ℓ`. If `w`
is a valuation ring of `X` stable under `G`, then `IsNormMod G ω ℓ w u` says the same for the
residue field of `w`.

The main results are that a unit of `w` that is a norm modulo `w` is a norm, for `ℓ` prime to
the residue characteristic (`IsNormMod.isNormAt`), and that a unit with residue algebraic over
the prime field `𝔽_p` is a norm modulo `w` (`isNormMod_of_pow_sub_mem`), since the norm of an
extension of finite fields is surjective. Compare J.-P. Serre, *Local Fields*, Chapter V, §2.
-/

namespace SectionConjecture.Standard.CyclicNorm

open Finset

section Valuation

variable {X : Type*} [Field X] (w : ValuationSubring X)

theorem sub_mem_nonunits_iff {x y : X} (hx : x ∈ w) (hy : y ∈ w) :
    x - y ∈ w.nonunits ↔
      IsLocalRing.residue w ⟨x, hx⟩ = IsLocalRing.residue w ⟨y, hy⟩ := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  rfl

theorem mem_of_mem_nonunits {x : X} (hx : x ∈ w.nonunits) : x ∈ w :=
  (w.valuation_le_one_iff x).mp (w.mem_nonunits_iff.mp hx).le

theorem mem_nonunits_iff_residue {x : X} (hx : x ∈ w) :
    x ∈ w.nonunits ↔ IsLocalRing.residue w ⟨x, hx⟩ = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]

theorem mul_mem_nonunits {x y : X} (hx : x ∈ w) (hy : y ∈ w.nonunits) : x * y ∈ w.nonunits := by
  rw [w.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((w.valuation_le_one_iff x).mpr hx)).trans_lt hy

theorem prod_sub_prod_mem {ι : Type*} (s : Finset ι) {a b : ι → X} (ha : ∀ i ∈ s, a i ∈ w)
    (hb : ∀ i ∈ s, b i ∈ w) (h : ∀ i ∈ s, a i - b i ∈ w.nonunits) :
    ∏ i ∈ s, a i - ∏ i ∈ s, b i ∈ w.nonunits := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have h1 := h i (mem_insert_self i s)
    have h2 := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj => hb j (mem_insert_of_mem hj)) fun j hj => h j (mem_insert_of_mem hj)
    have h3 : ∏ i ∈ s, a i ∈ w := prod_mem fun j hj => ha j (mem_insert_of_mem hj)
    rw [show a i * ∏ i ∈ s, a i - b i * ∏ i ∈ s, b i =
      (∏ i ∈ s, a i) * (a i - b i) + b i * (∏ i ∈ s, a i - ∏ i ∈ s, b i) by ring]
    exact add_mem (mul_mem_nonunits w h3 h1)
      (mul_mem_nonunits w (hb i (mem_insert_self i s)) h2)

theorem pow_sub_pow_mem {a b : X} (ha : a ∈ w) (hb : b ∈ w) (h : a - b ∈ w.nonunits) (n : ℕ) :
    a ^ n - b ^ n ∈ w.nonunits := by
  simpa using prod_sub_prod_mem w (range n) (a := fun _ => a) (b := fun _ => b)
    (fun _ _ => ha) (fun _ _ => hb) fun _ _ => h

/-- An integer prime to the residue characteristic is a unit. -/
theorem valuation_natCast_eq_one {p : ℕ} [Fact p.Prime] (hp : (p : X) ∈ w.nonunits) {c : ℕ}
    (hc : ¬ p ∣ c) : w.valuation (c : X) = 1 := by
  refine le_antisymm ((w.valuation_le_one_iff _).mpr (natCast_mem w c)) (not_lt.mp fun h => ?_)
  have hcop := Nat.isCoprime_iff_coprime.mpr (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hc)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (a : X) * p + b * c = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → X) hab
  have h2 : (a : X) * p + b * c ∈ w.nonunits :=
    add_mem (mul_mem_nonunits w (intCast_mem w a) hp)
      (mul_mem_nonunits w (intCast_mem w b) (w.mem_nonunits_iff.mpr h))
  rw [h1, w.mem_nonunits_iff, map_one] at h2
  exact h2.false

theorem valuation_eq_one_of_sub_mem {x y : X} (h : x - y ∈ w.nonunits)
    (hy : w.valuation y = 1) : w.valuation x = 1 := by
  have : w.valuation (x - y) < w.valuation y := by rw [hy]; exact w.mem_nonunits_iff.mp h
  simpa [hy] using Valuation.map_add_eq_of_lt_left (w.valuation) this

variable {G : Type*} [Group G] [MulSemiringAction G X]

/-- Elements with finite orbit keep their value under automorphisms that preserve `w`. -/
theorem valuation_smul (hw : ∀ (σ : G), ∀ x ∈ w, σ • x ∈ w) (σ : G) {x : X}
    (hx : (MulAction.orbit G x).Finite) : w.valuation (σ • x) = w.valuation x := by
  have hmono (σ : G) {a b : X} (h : w.valuation a ≤ w.valuation b) :
      w.valuation (σ • a) ≤ w.valuation (σ • b) := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [map_zero, le_zero_iff, map_eq_zero] at h
      simp [h]
    have hb' : σ • b ≠ 0 := (smul_ne_zero_iff_ne σ).mpr hb
    have h1 : a / b ∈ w := by
      rw [← w.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ h zero_le
    have h2 := (w.valuation_le_one_iff _).mpr (hw σ _ h1)
    rwa [smul_div₀', map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using hb')] at h2
  obtain ⟨n, hn, hfix⟩ : ∃ n, 0 < n ∧ σ ^ n • x = x := by
    have : Finite (MulAction.orbit G x) := hx
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => (⟨σ ^ i • x, MulAction.mem_orbit _ _⟩ : MulAction.orbit G x))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    have h' : σ ^ i • x = σ ^ j • x := congrArg Subtype.val h
    have : σ ^ i • (σ ^ (j - i) • x) = σ ^ i • x := by
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hlt.le, h']
    exact smul_left_cancel _ this
  have hiter : ∀ (a b : X) (_ : w.valuation a ≤ w.valuation b) (m : ℕ),
      w.valuation (σ ^ m • a) ≤ w.valuation (σ ^ m • b) := fun a b h m => hmono (σ ^ m) h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases le_total (w.valuation (σ • x)) (w.valuation x) with h | h
  · refine le_antisymm h ?_
    have key : ∀ m : ℕ, w.valuation (σ ^ (m + 1) • x) ≤ w.valuation (σ • x) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        refine le_trans ?_ ih
        have := hiter _ _ h (m + 1)
        rwa [smul_smul, ← pow_succ] at this
    simpa [hfix] using key m
  · refine le_antisymm ?_ h
    have key : ∀ m : ℕ, w.valuation (σ • x) ≤ w.valuation (σ ^ (m + 1) • x) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        refine le_trans ih ?_
        have := hiter _ _ h (m + 1)
        rwa [smul_smul, ← pow_succ] at this
    simpa [hfix] using key m

theorem smul_mem_nonunits (hw : ∀ (σ : G), ∀ x ∈ w, σ • x ∈ w) (σ : G) {x : X}
    (hx : x ∈ w.nonunits) : σ • x ∈ w.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx ⊢
  refine hx.imp (fun h => by rw [h, smul_zero]) fun h h' => h ?_
  have := hw σ⁻¹ _ h'
  rwa [← smul_inv'', inv_smul_smul] at this

theorem smul_sub_mem_nonunits (hw : ∀ (σ : G), ∀ x ∈ w, σ • x ∈ w) (σ : G) {x y : X}
    (hx : x - y ∈ w.nonunits) : σ • x - σ • y ∈ w.nonunits := by
  rw [← smul_sub]
  exact smul_mem_nonunits w hw σ hx

end Valuation

theorem choose_pow_mul_modEq {p : ℕ} [Fact p.Prime] (r m : ℕ) :
    (p ^ r * m).choose (p ^ r) ≡ m [MOD p] := by
  induction r with
  | zero => simp [Nat.ModEq.refl]
  | succ r ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat).trans ?_
    have h1 : p ^ (r + 1) * m = p * (p ^ r * m) := by ring
    have h2 : p ^ (r + 1) = p * p ^ r := by ring
    rw [h1, h2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp,
      Nat.mul_div_cancel_left _ hp]
    simpa using ih

section Lift

variable {X : Type*} [Field X] (w : ValuationSubring X) {G : Type*} [Group G]
  [MulSemiringAction G X]

/-- An element of the residue field of `w` fixed by `G` lifts to an element of `w` fixed by `G`,
up to a `p`-power and an integer prime to the residue characteristic `p`. -/
theorem exists_fixed_lift (hw : ∀ (σ : G), ∀ x ∈ w, σ • x ∈ w) (p : ℕ) [Fact p.Prime]
    {x : X} (hx : x ∈ w) (hfin : (MulAction.orbit G x).Finite)
    (hfix : ∀ σ : G, σ • x - x ∈ w.nonunits) :
    ∃ (y : X) (c r : ℕ), y ∈ w ∧ (∀ σ : G, σ • y = y) ∧ ¬ p ∣ c ∧
      y - c * x ^ p ^ r ∈ w.nonunits := by
  classical
  set O := hfin.toFinset with hO
  have hOne : O.Nonempty := ⟨x, hfin.mem_toFinset.mpr (MulAction.mem_orbit_self x)⟩
  have hOmem {a : X} (ha : a ∈ O) : ∃ σ : G, σ • x = a := hfin.mem_toFinset.mp ha
  have hOw {a : X} (ha : a ∈ O) : a ∈ w := by
    obtain ⟨σ, rfl⟩ := hOmem ha
    exact hw σ x hx
  have hOσ (σ : G) : O.image (σ • ·) = O := by
    refine Finset.eq_of_subset_of_card_le (fun b hb => ?_)
      (Finset.card_image_of_injective _ (MulAction.injective σ)).ge
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨τ, rfl⟩ := hOmem ha
    exact hfin.mem_toFinset.mpr ⟨σ * τ, mul_smul _ _ _⟩
  obtain ⟨r, m, hm, hcard⟩ := Nat.exists_eq_pow_mul_and_not_dvd hOne.card_pos.ne' p
    (Fact.out : p.Prime).ne_one
  refine ⟨∑ t ∈ O.powersetCard (p ^ r), ∏ a ∈ t, a, O.card.choose (p ^ r), r, ?_, fun σ => ?_,
    ?_, ?_⟩
  · refine sum_mem fun t ht => prod_mem fun a ha => hOw ((Finset.mem_powersetCard.mp ht).1 ha)
  · rw [Finset.smul_sum]
    refine Finset.sum_bij (fun t _ => t.image (σ • ·)) (fun t ht => ?_) (fun t _ t' _ h => ?_)
      (fun t ht => ?_) fun t _ => ?_
    · rw [Finset.mem_powersetCard] at ht ⊢
      refine ⟨?_, ?_⟩
      · rw [← hOσ σ]
        exact Finset.image_subset_image ht.1
      · rw [Finset.card_image_of_injective _ (MulAction.injective σ), ht.2]
    · exact Finset.image_injective (MulAction.injective σ) h
    · rw [Finset.mem_powersetCard] at ht
      refine ⟨t.image (σ⁻¹ • ·), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · rw [← hOσ σ⁻¹]
          exact Finset.image_subset_image ht.1
        · rw [Finset.card_image_of_injective _ (MulAction.injective σ⁻¹), ht.2]
      · simp [Finset.image_image, Function.comp_def]
    · rw [Finset.prod_image fun a _ b _ h => MulAction.injective σ h, Finset.smul_prod']
  · intro h
    have := choose_pow_mul_modEq (p := p) r m
    rw [← hcard] at this
    exact hm ((Nat.ModEq.dvd_iff this dvd_rfl).mp h)
  · have hterm : ∀ t ∈ O.powersetCard (p ^ r), ∏ a ∈ t, a - x ^ p ^ r ∈ w.nonunits := by
      intro t ht
      rw [Finset.mem_powersetCard] at ht
      have h1 : ∏ a ∈ t, a ∈ w := prod_mem fun a ha => hOw (ht.1 ha)
      rw [sub_mem_nonunits_iff w h1 (pow_mem hx _)]
      have h2 : (⟨∏ a ∈ t, a, h1⟩ : w) = ∏ a ∈ t.attach, ⟨a, hOw (ht.1 a.2)⟩ := by
        refine Subtype.ext ?_
        rw [SubmonoidClass.coe_finsetProd]
        exact (Finset.prod_attach t fun a => a).symm
      have h3 : (⟨x ^ p ^ r, pow_mem hx _⟩ : w) = ⟨x, hx⟩ ^ p ^ r := rfl
      rw [h2, h3, map_prod, map_pow]
      refine (Finset.prod_eq_pow_card (b := IsLocalRing.residue w ⟨x, hx⟩) fun a _ => ?_).trans
        (by rw [Finset.card_attach, ht.2])
      obtain ⟨σ, hσ⟩ := hOmem (ht.1 a.2)
      rw [← sub_mem_nonunits_iff w (hOw (ht.1 a.2)) hx, ← hσ]
      exact hfix σ
    have : ∑ t ∈ O.powersetCard (p ^ r), ∏ a ∈ t, a - O.card.choose (p ^ r) * x ^ p ^ r =
        ∑ t ∈ O.powersetCard (p ^ r), (∏ a ∈ t, a - x ^ p ^ r) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [this]
    exact sum_mem hterm

omit [MulSemiringAction G X] [Group G] in
/-- Roots of unity of order prime to the residue characteristic are determined by their residues. -/
theorem eq_one_of_pow_eq_one {n : ℕ} (hn : w.valuation (n : X) = 1) {q : X} (hq : q ^ n = 1)
    (hq1 : q - 1 ∈ w.nonunits) : q = 1 := by
  by_contra hne
  have hsum : ∑ i ∈ range n, q ^ i = 0 := by
    have := geom_sum_mul q n
    rw [hq, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
  have hqw : q ∈ w := by simpa using add_mem (mem_of_mem_nonunits w hq1) w.one_mem
  have hres : IsLocalRing.residue w ⟨q, hqw⟩ = 1 := by
    rw [← map_one (IsLocalRing.residue w)]
    exact (sub_mem_nonunits_iff w hqw w.one_mem).mp hq1
  have h1 : IsLocalRing.residue w (∑ i ∈ range n, (⟨q, hqw⟩ : w) ^ i) = 0 := by
    have : ∑ i ∈ range n, (⟨q, hqw⟩ : w) ^ i = 0 := Subtype.ext (by simpa using hsum)
    rw [this, map_zero]
  rw [map_sum] at h1
  simp only [map_pow, hres, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
  rw [← map_natCast (IsLocalRing.residue w), IsLocalRing.residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff, w.mem_nonunits_iff] at h1
  exact h1.ne (by simpa using hn)

/-- An element `v ≡ 1` fixed by `G` is an `ℓ`-th power of an element fixed by `G`. -/
theorem exists_pow_eq_of_sub_one_mem [IsAlgClosed X]
    (hw : ∀ (σ : G), ∀ x ∈ w, σ • x ∈ w) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hℓw : w.valuation (ℓ : X) = 1) {v : X} (hv : v - 1 ∈ w.nonunits)
    (hfix : ∀ σ : G, σ • v = v) :
    ∃ t : X, (∀ σ : G, σ • t = t) ∧ t ^ ℓ = v := by
  classical
  have hℓ0 : (ℓ : X) ≠ 0 := fun h => by simp [h] at hℓw
  have hv1 : w.valuation v = 1 := valuation_eq_one_of_sub_mem w hv (map_one _)
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
  -- a root `t ≡ 1`
  obtain ⟨t, ht, ht1⟩ : ∃ t : X, t ^ ℓ = v ∧ t - 1 ∈ w.nonunits := by
    by_contra! hne
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_pow_nat_eq v hℓ
    have : NeZero (ℓ : X) := ⟨hℓ0⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X ℓ
    have hprod := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ hℓ ht₀)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Polynomial.eval_C, Polynomial.eval_prod] at hprod
    have h1 : w.valuation (1 - v) < 1 := by
      rw [Valuation.map_sub_swap]
      exact w.mem_nonunits_iff.mp hv
    rw [hprod, map_prod] at h1
    refine h1.not_ge (Finset.one_le_prod fun i _ => ?_)
    have h2 := hne (ζ ^ i * t₀) (by rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one,
      one_pow, one_mul, ht₀])
    rwa [w.mem_nonunits_iff, not_lt, Valuation.map_sub_swap] at h2
  refine ⟨t, fun σ => ?_, ht⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hv0 (by rw [← ht, zero_pow hℓ.ne'])
  have htw : w.valuation t = 1 := valuation_eq_one_of_sub_mem w ht1 (map_one _)
  set q := σ • t / t with hq
  have hqℓ : q ^ ℓ = 1 := by
    rw [hq, div_pow, ← smul_pow', ht, hfix, div_self hv0]
  have hq1 : q - 1 ∈ w.nonunits := by
    have h1 : σ • t - t ∈ w.nonunits := by
      have := sub_mem (smul_sub_mem_nonunits w hw σ ht1) ht1
      simpa using this
    rw [w.mem_nonunits_iff] at h1 ⊢
    rwa [hq, div_sub_one ht0, map_div₀, htw, div_one]
  exact (div_eq_one_iff_eq ht0).mp (eq_one_of_pow_eq_one w hℓw hqℓ hq1)

end Lift

section Norm

variable {X : Type*} [Field X] (G : Type*) [Group G] [MulSemiringAction G X] (ω : X) (ℓ : ℕ)

/-- `G` acts on `ω` through a cyclic group of prime order `ℓ` or trivially, and the conjugates
of `ω` are powers of `ω`. -/
structure IsCyclicOn : Prop where
  exists_pow : ∀ σ : G, ∃ e : ℕ, σ • ω = ω ^ e
  pow_smul : ∀ σ : G, σ ^ ℓ • ω = ω
  exists_smul_eq : ∀ σ τ : G, σ • ω ≠ ω → ∃ j : ℕ, τ • ω = σ ^ j • ω

/-- If `G` moves `ω`, then `u` is the norm of an element `z` of the field generated by `ω` over
the fixed field of `G`; that is, of an element fixed by the stabilizer of `ω`. -/
def IsNormAt (u : X) : Prop :=
  ∀ σ : G, σ • ω ≠ ω → ∃ z : X, (∀ τ : G, τ • ω = ω → τ • z = z) ∧
    ∏ j ∈ range ℓ, σ ^ j • z = u

/-- The condition `IsNormAt` for the residue field of a valuation ring `w` stable under `G`. -/
def IsNormMod (w : ValuationSubring X) (u : X) : Prop :=
  ∀ σ : G, σ • ω ≠ ω → ∃ z ∈ w, (∀ τ : G, τ • ω = ω → τ • z - z ∈ w.nonunits) ∧
    ∏ j ∈ range ℓ, σ ^ j • z - u ∈ w.nonunits

variable {G ω ℓ}

theorem IsCyclicOn.smul_pow_smul (h : IsCyclicOn G ω ℓ) {σ τ : G} {k : ℕ}
    (hk : τ • ω = σ ^ k • ω) {y : X} (hy : ∀ ρ : G, ρ • ω = ω → ρ • y = y) (j : ℕ) :
    τ • σ ^ j • y = σ ^ (j + k) • y := by
  have hω : τ • σ ^ j • ω = σ ^ (j + k) • ω := by
    obtain ⟨e, he⟩ := h.exists_pow (σ ^ j)
    rw [he, smul_pow', hk, ← smul_pow', ← he, smul_smul, ← pow_add, add_comm]
  have := hy ((σ ^ (j + k))⁻¹ * (τ * σ ^ j)) (by
    rw [mul_smul, mul_smul, hω, inv_smul_smul])
  rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this

/-- The norm of an element fixed by the stabilizer of `ω` is fixed by `G`. -/
theorem IsCyclicOn.smul_prod (h : IsCyclicOn G ω ℓ) {σ : G} (hσ : σ • ω ≠ ω) {y : X}
    (hy : ∀ ρ : G, ρ • ω = ω → ρ • y = y) (τ : G) :
    τ • ∏ j ∈ range ℓ, σ ^ j • y = ∏ j ∈ range ℓ, σ ^ j • y := by
  obtain ⟨k, hk⟩ := h.exists_smul_eq σ τ hσ
  rw [Finset.smul_prod']
  simp_rw [h.smul_pow_smul hk hy]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have h1 := Finset.prod_range_succ (fun j => σ ^ (j + k) • y) ℓ
    have h2 := Finset.prod_range_succ' (fun j => σ ^ (j + k) • y) ℓ
    have h3 : σ ^ (ℓ + k) • y = σ ^ (0 + k) • y := by
      rw [add_comm ℓ, pow_add, mul_smul, hy _ (h.pow_smul σ), zero_add]
    rw [h1, h3] at h2
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have := mul_right_cancel₀ ((smul_ne_zero_iff_ne _).mpr hy0) h2
    rw [this]
    exact Finset.prod_congr rfl fun j _ => by rw [add_right_comm, add_assoc]

/-- It suffices that a power of `u` with exponent prime to `ℓ` is a norm. -/
theorem exists_norm_of_pow {σ : G} {u : X} (hu : ∀ τ : G, τ • u = u) (hu0 : u ≠ 0) {m : ℕ}
    (hm : Nat.Coprime m ℓ) {z : X} (hz : ∀ τ : G, τ • ω = ω → τ • z = z)
    (hzu : ∏ j ∈ range ℓ, σ ^ j • z = u ^ m) :
    ∃ z : X, (∀ τ : G, τ • ω = ω → τ • z = z) ∧ ∏ j ∈ range ℓ, σ ^ j • z = u := by
  have hsm (τ : G) (x : X) (n : ℤ) : τ • x ^ n = (τ • x) ^ n :=
    map_zpow₀ (MulSemiringAction.toRingHom G X τ) x n
  refine ⟨z ^ (m.gcdA ℓ) * u ^ (m.gcdB ℓ), fun τ hτ => ?_, ?_⟩
  · rw [smul_mul', hsm, hsm, hz τ hτ, hu]
  · simp_rw [smul_mul', hsm, hu]
    rw [Finset.prod_mul_distrib, Finset.prod_zpow, hzu, prod_const, card_range,
      ← zpow_natCast u m, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hu0,
      mul_comm (m.gcdB ℓ), ← Nat.gcd_eq_gcd_ab, hm.gcd_eq_one]
    simp

/-- **Norms lift from the residue field.** If `ℓ` is prime to the residue characteristic, a unit
fixed by `G` that is a norm modulo `w` is a norm. -/
theorem IsNormMod.isNormAt [IsAlgClosed X] {w : ValuationSubring X} (hG : IsCyclicOn G ω ℓ)
    (hfin : ∀ x : X, (MulAction.orbit G x).Finite) (hw : ∀ (σ : G), ∀ x ∈ w, σ • x ∈ w)
    {p : ℕ} [Fact p.Prime] (hp : (p : X) ∈ w.nonunits) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) {u : X}
    (hu : ∀ τ : G, τ • u = u) (huw : w.valuation u = 1) (h : IsNormMod G ω ℓ w u) :
    IsNormAt G ω ℓ u := by
  intro σ hσ
  obtain ⟨x, hx, hxfix, hxu⟩ := h σ hσ
  have hu0 : u ≠ 0 := fun h => by simp [h] at huw
  have huw' : u ∈ w := (w.valuation_le_one_iff u).mp huw.le
  have hunit {c : ℕ} (hc : ¬ p ∣ c) := valuation_natCast_eq_one w hp hc
  let G' := MulAction.stabilizer G ω
  obtain ⟨y, c, r, hy, hyfix, hc, hyx⟩ := exists_fixed_lift (G := G') w (fun σ x hx => hw σ x hx)
    p hx ((hfin x).subset fun a ⟨τ, hτ⟩ => ⟨τ, hτ⟩) (fun τ => hxfix τ τ.2)
  have hyfix' (ρ : G) (hρ : ρ • ω = ω) : ρ • y = y := hyfix ⟨ρ, hρ⟩
  set P := ∏ j ∈ range ℓ, σ ^ j • y with hP
  have hc1 := hunit hc
  have hc0 : (c : X) ≠ 0 := fun h => by simp [h] at hc1
  set d := (c : X) ^ ℓ * u ^ p ^ r with hd
  have hd1 : w.valuation d = 1 := by simp [hd, hc1, huw]
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd1
  have hcast (τ : G) : τ • (c : X) = c := map_natCast (MulSemiringAction.toRingHom G X τ) c
  have hcw : (c : X) ∈ w := natCast_mem w c
  have hPd : P - d ∈ w.nonunits := by
    have h1 : P - ∏ j ∈ range ℓ, σ ^ j • (c * x ^ p ^ r) ∈ w.nonunits :=
      prod_sub_prod_mem w _ (fun j _ => hw _ _ hy)
        (fun j _ => hw _ _ (mul_mem hcw (pow_mem hx _)))
        fun j _ => smul_sub_mem_nonunits w hw _ hyx
    have h2 : ∏ j ∈ range ℓ, σ ^ j • ((c : X) * x ^ p ^ r) =
        c ^ ℓ * (∏ j ∈ range ℓ, σ ^ j • x) ^ p ^ r := by
      simp_rw [smul_mul', hcast, smul_pow']
      rw [prod_mul_distrib, prod_const, card_range, prod_pow]
    have h3 : (c : X) ^ ℓ * (∏ j ∈ range ℓ, σ ^ j • x) ^ p ^ r - d ∈ w.nonunits := by
      have := pow_sub_pow_mem w (prod_mem fun j _ => hw _ _ hx) huw' hxu (p ^ r)
      rw [w.mem_nonunits_iff] at this ⊢
      rwa [hd, ← mul_sub, map_mul, map_pow, hc1, one_pow, one_mul]
    rw [h2] at h1
    simpa using add_mem h1 h3
  obtain ⟨t, ht, htℓ⟩ := exists_pow_eq_of_sub_one_mem (G := G) w hw hℓ.pos
    (hunit fun h => hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).mp h).symm) (v := P / d)
    (by
      rw [w.mem_nonunits_iff] at hPd ⊢
      rwa [div_sub_one hd0, map_div₀, hd1, div_one])
    (fun τ => by
      rw [smul_div₀', hG.smul_prod hσ hyfix', hd, smul_mul', smul_pow', smul_pow', hu]
      rw [hcast])
  have hP0 : P ≠ 0 := by
    intro h0
    have := valuation_eq_one_of_sub_mem w hPd hd1
    simp [h0] at this
  refine exists_norm_of_pow (G := G) hu hu0 (m := p ^ r) (z := y / (c * t))
    (Nat.Coprime.pow_left _ ((Nat.coprime_primes Fact.out hℓ).mpr hℓp.symm))
    (fun τ hτ => by rw [smul_div₀', smul_mul', hcast, ht, hyfix' τ hτ]) ?_
  simp_rw [smul_div₀', smul_mul', hcast, ht]
  rw [prod_div_distrib, prod_const, card_range, mul_pow, htℓ, ← hP]
  field_simp
  exact hd

/-- The norm to the fixed field of the group generated by `φ`. -/
theorem algebraMap_norm_of_generator {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (φ : E ≃ₐ[K] E)
    (hφ : ∀ g : E ≃ₐ[K] E, g ∈ Subgroup.zpowers φ) (z : E) :
    algebraMap K E (Algebra.norm K z) = ∏ j ∈ range (orderOf φ), (φ ^ j) z := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, ← IsCyclic.image_range_orderOf hφ,
    Finset.prod_image fun i hi j hj h => pow_injOn_Iio_orderOf (by simpa using hi)
      (by simpa using hj) h]

theorem algebraMap_norm_fixedField_zpowers {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (φ : E ≃ₐ[K] E) (z : E) :
    algebraMap (IntermediateField.fixedField (Subgroup.zpowers φ)) E
      (Algebra.norm (IntermediateField.fixedField (Subgroup.zpowers φ)) z) =
      ∏ j ∈ range (orderOf φ), (φ ^ j) z := by
  set K' := IntermediateField.fixedField (Subgroup.zpowers φ)
  have : IsGalois K' E := IsGalois.of_fixed_field E (Subgroup.zpowers φ)
  let φ' : E ≃ₐ[K'] E := { φ with commutes' := fun a => a.2 ⟨φ, Subgroup.mem_zpowers φ⟩ }
  have hφ' (j : ℕ) : (φ' ^ j).restrictScalars K = φ ^ j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, pow_succ, ← ih]; rfl
  have hinj : Function.Injective (AlgEquiv.restrictScalars K : (E ≃ₐ[K'] E) → E ≃ₐ[K] E) :=
    AlgEquiv.restrictScalars_injective K
  have hord : orderOf φ' = orderOf φ := by
    refine orderOf_eq_orderOf_iff.mpr fun n => ?_
    rw [← hφ' n, ← hinj.eq_iff]
    rfl
  rw [algebraMap_norm_of_generator φ' (fun g => ?_), hord]
  · exact Finset.prod_congr rfl fun j _ => by rw [← hφ' j]; rfl
  · have h1 : g.restrictScalars K ∈ K'.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => g.commutes ⟨x, hx⟩
    rw [IntermediateField.fixingSubgroup_fixedField] at h1
    have : Finite (E ≃ₐ[K] E) := inferInstance
    classical
    obtain ⟨n, -, hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp h1)
    exact ⟨n, hinj (by simpa [hφ' n] using hn)⟩

/-- **Norms of finite fields.** A unit fixed by `G` whose residue is algebraic over the prime
field is a norm modulo `w`. -/
theorem isNormMod_of_pow_sub_mem {w : ValuationSubring X} (hG : IsCyclicOn G ω ℓ)
    (hw : ∀ (σ : G), ∀ x ∈ w, σ • x ∈ w) {p : ℕ} [Fact p.Prime] (hp : (p : X) ∈ w.nonunits)
    (hℓ : ℓ.Prime) (hω : ω ∈ w) (hωalg : ∃ n, 0 < n ∧ ω ^ p ^ n - ω ∈ w.nonunits)
    (hfaith : ∀ σ : G, σ • ω - ω ∈ w.nonunits → σ • ω = ω) {u : X} (huw : u ∈ w)
    (hu : ∀ τ : G, τ • u = u) (hualg : ∃ n, 0 < n ∧ u ^ p ^ n - u ∈ w.nonunits) :
    IsNormMod G ω ℓ w u := by
  classical
  intro σ hσ
  let : MulSemiringAction G w :=
    { smul := fun τ x => ⟨τ • (x : X), hw τ x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul G (x : X))
      mul_smul := fun τ ρ x => Subtype.ext (mul_smul τ ρ (x : X))
      smul_zero := fun τ => Subtype.ext (smul_zero τ)
      smul_add := fun τ x y => Subtype.ext (smul_add τ (x : X) y)
      smul_one := fun τ => Subtype.ext (smul_one τ)
      smul_mul := fun τ x y => Subtype.ext (smul_mul' τ (x : X) y) }
  let κ := IsLocalRing.ResidueField w
  let R : w →+* κ := IsLocalRing.residue w
  have hR (τ : G) {x : X} (hx : x ∈ w) : R ⟨τ • x, hw τ x hx⟩ = τ • R ⟨x, hx⟩ := rfl
  have hRn {x y : X} (hx : x ∈ w) (hy : y ∈ w) : x - y ∈ w.nonunits ↔ R ⟨x, hx⟩ = R ⟨y, hy⟩ :=
    sub_mem_nonunits_iff w hx hy
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast R]
    exact (mem_nonunits_iff_residue w (natCast_mem w p)).mp hp)
  let : Algebra (ZMod p) κ := ZMod.algebra κ p
  have hint {x : X} (hx : x ∈ w) (h : ∃ n, 0 < n ∧ x ^ p ^ n - x ∈ w.nonunits) :
      IsIntegral (ZMod p) (R ⟨x, hx⟩) := by
    obtain ⟨n, hn, h⟩ := h
    have h1 : R ⟨x, hx⟩ ^ p ^ n = R ⟨x, hx⟩ := (hRn (pow_mem hx _) hx).mp h
    refine ⟨Polynomial.X ^ p ^ n - Polynomial.X, Polynomial.monic_X_pow_sub ?_, by simp [h1]⟩
    rw [Polynomial.degree_X]
    exact_mod_cast Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
  set ω' := R ⟨ω, hω⟩ with hω'
  set u' := R ⟨u, huw⟩ with hu'
  have hu'fix (τ : G) : τ • u' = u' := by
    rw [hu', ← hR]
    exact congrArg R (Subtype.ext (hu τ))
  let F₂ := IntermediateField.adjoin (ZMod p) ({ω', u'} : Set κ)
  have : FiniteDimensional (ZMod p) F₂ := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rcases hx with rfl | rfl
    · exact hint hω hωalg
    · exact hint huw hualg
  have : Finite F₂ := Module.finite_of_finite (ZMod p)
  have hωF : ω' ∈ F₂ := IntermediateField.subset_adjoin _ _ (.inl rfl)
  have huF : u' ∈ F₂ := IntermediateField.subset_adjoin _ _ (.inr rfl)
  let act (τ : G) : κ →ₐ[ZMod p] κ :=
    { MulSemiringAction.toRingHom G κ τ with
      commutes' := fun a => RingHom.congr_fun (Subsingleton.elim
        ((MulSemiringAction.toRingHom G κ τ).comp (algebraMap (ZMod p) κ))
        (algebraMap (ZMod p) κ)) a }
  have hactω (τ : G) : ∃ e : ℕ, τ • ω' = ω' ^ e := by
    obtain ⟨e, he⟩ := hG.exists_pow τ
    exact ⟨e, by rw [hω', ← hR, ← map_pow]; exact congrArg R (Subtype.ext he)⟩
  have hstab (τ : G) (x : F₂) : act τ x ∈ F₂ := by
    have : F₂ ≤ F₂.comap (act τ) := by
      refine IntermediateField.adjoin_le_iff.mpr fun x hx => ?_
      rcases hx with rfl | rfl
      · obtain ⟨e, he⟩ := hactω τ
        change τ • ω' ∈ F₂
        rw [he]
        exact pow_mem hωF e
      · change τ • u' ∈ F₂
        rwa [hu'fix]
    exact this x.2
  let ψ : F₂ →ₐ[ZMod p] F₂ := ((act σ).comp F₂.val).codRestrict F₂.toSubalgebra (hstab σ)
  let φ : F₂ ≃ₐ[ZMod p] F₂ := AlgEquiv.ofBijective ψ
    (Finite.injective_iff_bijective.mp ψ.toRingHom.injective)
  have hφ (j : ℕ) (x : F₂) : (((φ ^ j) x : F₂) : κ) = σ ^ j • (x : κ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_smul, AlgEquiv.mul_apply, ← ih]
      rfl
  have hfixF {τ : G} (hτ : τ • ω' = ω') (x : F₂) : τ • (x : κ) = x := by
    have : F₂ ≤ (AlgHom.equalizer (act τ) (AlgHom.id _ κ)).toIntermediateField
        (fun x hx => by
          change act τ x⁻¹ = x⁻¹
          rw [map_inv₀]
          exact congrArg _ hx) := by
      refine IntermediateField.adjoin_le_iff.mpr fun x hx => ?_
      rcases hx with rfl | rfl
      · exact hτ
      · exact hu'fix τ
    exact this x.2
  have hord : orderOf φ = ℓ := by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    refine orderOf_eq_prime (AlgEquiv.ext fun x => Subtype.ext ?_) fun h => hσ ?_
    · rw [hφ]
      refine hfixF ?_ x
      rw [hω', ← hR]
      exact congrArg R (Subtype.ext (hG.pow_smul σ))
    · refine hfaith σ ((hRn (hw σ _ hω) hω).mpr ?_)
      have := hφ 1 ⟨ω', hωF⟩
      rw [pow_one, h, pow_one] at this
      exact this.symm
  let K' := IntermediateField.fixedField (Subgroup.zpowers φ)
  have huK : (⟨u', huF⟩ : F₂) ∈ K' := by
    rintro ⟨g, hg⟩
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hg)
    refine Subtype.ext ((hφ n _).trans ?_)
    exact hu'fix _
  obtain ⟨z, hz⟩ := FiniteField.norm_surjective K' F₂ ⟨_, huK⟩
  obtain ⟨⟨x, hx⟩, hxz⟩ := IsLocalRing.residue_surjective (z : κ)
  refine ⟨x, hx, fun τ hτ => ?_, ?_⟩
  · rw [hRn (hw τ x hx) hx, hR τ hx]
    change τ • IsLocalRing.residue w _ = IsLocalRing.residue w _
    rw [hxz]
    refine hfixF ?_ z
    rw [hω', ← hR]
    exact congrArg R (Subtype.ext hτ)
  · have h1 : ∏ j ∈ range ℓ, σ ^ j • x ∈ w := prod_mem fun j _ => hw _ x hx
    rw [hRn h1 huw]
    have h2 : (⟨_, h1⟩ : w) = ∏ j ∈ range ℓ, ⟨σ ^ j • x, hw _ x hx⟩ :=
      Subtype.ext (by rw [SubmonoidClass.coe_finsetProd])
    rw [h2, map_prod]
    have h3 := congrArg (algebraMap K' F₂) hz
    rw [algebraMap_norm_fixedField_zpowers, hord] at h3
    have h4 := congrArg F₂.val h3
    rw [map_prod] at h4
    refine (Finset.prod_congr rfl fun j _ => ?_).trans h4
    rw [hR _ hx]
    change σ ^ j • IsLocalRing.residue w _ = (((φ ^ j) z : F₂) : κ)
    rw [hφ, hxz]

omit [MulSemiringAction G X] [Group G] in
theorem valuation_eq_one_of_pow_eq_one (w : ValuationSubring X) {n : ℕ} (hn : 0 < n)
    (hω : ω ^ n = 1) : w.valuation ω = 1 := by
  have h := congrArg w.valuation hω
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp h

/-- The conjugates of a root of unity of order prime to the residue characteristic are determined by
their residues. -/
theorem smul_eq_of_sub_mem (w : ValuationSubring X) {n : ℕ} (hn : 0 < n)
    (hnw : w.valuation (n : X) = 1) (hω : ω ^ n = 1) (σ : G)
    (h : σ • ω - ω ∈ w.nonunits) : σ • ω = ω := by
  have hω1 := valuation_eq_one_of_pow_eq_one w hn hω
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω1
  refine (div_eq_one_iff_eq hω0).mp (eq_one_of_pow_eq_one w hnw ?_ ?_)
  · rw [div_pow, ← smul_pow', hω, smul_one, div_one]
  · rw [w.mem_nonunits_iff] at h ⊢
    rwa [div_sub_one hω0, map_div₀, hω1, div_one]

end Norm

end SectionConjecture.Standard.CyclicNorm
