import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Automorphisms that preserve two valuation rings

Let `M` be an algebraically closed field, algebraic over `K`, and let `σ` be an automorphism of
`M / K` that preserves two valuation rings `W₁` and `W₂` of `M`, neither of which contains the
other. Then `σ` acts trivially on the residue field of `W₁ ⊔ W₂`
(`IndependentValuations.inert_sup`).

This is F. K. Schmidt's theorem that a field which is henselian for two independent valuations is
separably closed (Engler–Prestel, *Valued fields*, Theorem 4.4.1), in the form in which we
need it. The proof is the usual one, by approximation: a monic polynomial `g` over the fixed field
of `σ` that is close to the polynomial with roots `σ ^ i x` for `W₁`, and close to a polynomial
with distinct roots in the fixed field for `W₂`, has all its roots in the fixed field, and one of
these roots is close to `x` for `W₁`.
-/

namespace SectionConjecture.Standard.IndependentValuations

open Polynomial hiding map_ne_zero

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- The automorphism `σ` preserves the valuation ring `W`. -/
def Stab (W : ValuationSubring M) (σ : M ≃ₐ[K] M) : Prop := ∀ x, σ x ∈ W ↔ x ∈ W

/-- The automorphism `σ` maps `W` to itself and acts trivially on the residue field of `W`. -/
def Inert (W : ValuationSubring M) (σ : M ≃ₐ[K] M) : Prop :=
  ∀ x ∈ W, W.valuation (σ x - x) < 1

theorem valuation_le_iff_div {W : ValuationSubring M} {x y : M} (hy : y ≠ 0) :
    W.valuation x ≤ W.valuation y ↔ x / y ∈ W := by
  rw [← W.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hy))]

namespace Stab

variable {W : ValuationSubring M} {σ τ : M ≃ₐ[K] M}

theorem le_iff (h : Stab W σ) (x y : M) :
    W.valuation (σ x) ≤ W.valuation (σ y) ↔ W.valuation x ≤ W.valuation y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [valuation_le_iff_div hy, valuation_le_iff_div (by simpa using hy), ← map_div₀, h]

theorem lt_iff (h : Stab W σ) (x y : M) :
    W.valuation (σ x) < W.valuation (σ y) ↔ W.valuation x < W.valuation y := by
  rw [← not_le, h.le_iff, not_le]

theorem lt_one_iff (h : Stab W σ) (x : M) : W.valuation (σ x) < 1 ↔ W.valuation x < 1 := by
  simpa using h.lt_iff x 1

theorem one : Stab W (1 : M ≃ₐ[K] M) := fun _ => Iff.rfl

theorem mul (hσ : Stab W σ) (hτ : Stab W τ) : Stab W (σ * τ) := fun x => by
  rw [AlgEquiv.mul_apply, hσ, hτ]

theorem inv (hσ : Stab W σ) : Stab W σ⁻¹ := fun x => by
  rw [← hσ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem pow (hσ : Stab W σ) (n : ℕ) : Stab W (σ ^ n) := by
  induction n with
  | zero => exact pow_zero σ ▸ one
  | succ n ih => rw [pow_succ]; exact ih.mul hσ

end Stab

open scoped Pointwise in
/-- An automorphism lies in the decomposition group of `W` exactly when it preserves `W`. -/
theorem mem_decompositionSubgroup_iff_stab {W : ValuationSubring M} {σ : M ≃ₐ[K] M} :
    σ ∈ ValuationSubring.decompositionSubgroup K W ↔ Stab W σ := by
  constructor
  · intro h x
    have h' : σ • W = W := h
    conv_lhs => rw [← h']
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  · intro h
    change σ • W = W
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h]
    change σ (σ⁻¹ x) ∈ W ↔ _
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

/-- Orbits of automorphisms of an algebraic extension are finite. -/
theorem exists_pow_apply_eq [Algebra.IsAlgebraic K M] (σ : M ≃ₐ[K] M) (x : M) :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x := by
  have hx := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  have hp : minpoly K x ≠ 0 := minpoly.ne_zero hx.isIntegral
  let s := (minpoly K x).rootSet M
  have hσ : ∀ y ∈ s, σ y ∈ s := fun y hy => by
    simp only [s, mem_rootSet] at hy ⊢
    refine ⟨hp, ?_⟩
    rw [← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, hy.2, map_zero]
  let f : s → s := fun y => ⟨σ y, hσ y y.2⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (σ.injective (congrArg Subtype.val hab))
  have hxs : x ∈ s := by simp [s, mem_rootSet, hp]
  obtain ⟨m, hm, hmx⟩ := hf.mem_periodicPts ⟨x, hxs⟩
  refine ⟨m, hm, ?_⟩
  have key : ∀ (n : ℕ) (y : s), ((f^[n] y : s) : M) = (σ ^ n) y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply, ih, pow_succ, AlgEquiv.mul_apply]
  rw [← key m ⟨x, hxs⟩]
  exact congrArg Subtype.val hmx

/-- If `σ W` contains `W`, then `σ W = W`. -/
theorem stab_of_forall [Algebra.IsAlgebraic K M] {W : ValuationSubring M} {σ : M ≃ₐ[K] M}
    (h : ∀ x ∈ W, σ x ∈ W) : Stab W σ := by
  refine fun x => ⟨fun hx => ?_, h x⟩
  have h1 : ∀ (n : ℕ) (y : M), y ∈ W → (σ ^ n) y ∈ W := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (h y hy)
  obtain ⟨m, hm, hmx⟩ := exists_pow_apply_eq σ x
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one, pow_succ, AlgEquiv.mul_apply] at hmx
  rw [← hmx]
  exact h1 n _ hx

namespace Inert

variable {W : ValuationSubring M} {σ τ : M ≃ₐ[K] M}

theorem mem (h : Inert W σ) {x : M} (hx : x ∈ W) : σ x ∈ W := by
  have := add_mem (W.mem_of_valuation_le_one _ (h x hx).le) hx
  simpa using this

theorem stab [Algebra.IsAlgebraic K M] (h : Inert W σ) : Stab W σ :=
  stab_of_forall fun _ => h.mem

theorem one : Inert W (1 : M ≃ₐ[K] M) := fun x _ => by simp

theorem mul (hσ : Inert W σ) (hτ : Inert W τ) : Inert W (σ * τ) := fun x hx => by
  have h1 := W.valuation.map_add_lt (hσ _ (hτ.mem hx)) (hτ x hx)
  simpa using h1

theorem inv [Algebra.IsAlgebraic K M] (hσ : Inert W σ) : Inert W σ⁻¹ := fun x hx => by
  have hs := hσ.stab
  have h1 := hσ (σ⁻¹ x) ((hs.inv x).mpr hx)
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h1
  rwa [Valuation.map_sub_swap]

theorem pow (hσ : Inert W σ) (n : ℕ) : Inert W (σ ^ n) := by
  induction n with
  | zero => exact pow_zero σ ▸ one
  | succ n ih => rw [pow_succ]; exact ih.mul hσ

/-- Conjugation by automorphisms that preserve `W` preserves the inertia group. -/
theorem conj [Algebra.IsAlgebraic K M] (hσ : Inert W σ) (hτ : Stab W τ) :
    Inert W (τ * σ * τ⁻¹) := fun x hx => by
  have h1 := hσ (τ⁻¹ x) ((hτ.inv x).mpr hx)
  rw [← hτ.lt_one_iff, map_sub, ← AlgEquiv.mul_apply τ τ⁻¹, mul_inv_cancel,
    AlgEquiv.one_apply] at h1
  exact h1

end Inert

/-! ### Two valuation rings -/

section Sup

variable {W₁ W₂ : ValuationSubring M}

theorem exists_eq_add_of_mem_sup {x : M} (hx : x ∈ W₁ ⊔ W₂) :
    ∃ u ∈ W₁, ∃ v ∈ W₂, x = u + v := by
  have key : ∀ u ∈ W₁, ∀ v ∈ W₂, ∃ a ∈ W₁, ∃ b ∈ W₂, u * v = a + b := by
    intro u hu v hv
    by_cases hv1 : v ∈ W₁
    · exact ⟨u * v, mul_mem hu hv1, 0, zero_mem _, by simp⟩
    by_cases hu2 : u ∈ W₂
    · exact ⟨0, zero_mem _, u * v, mul_mem hu2 hv, by simp⟩
    have hv0 : v ≠ 0 := by rintro rfl; exact hv1 (zero_mem _)
    have hu0 : u ≠ 0 := by rintro rfl; exact hu2 (zero_mem _)
    have h1 : W₁.valuation u < W₁.valuation v := by
      rw [← ValuationSubring.valuation_le_one_iff, not_le] at hv1
      exact ((W₁.valuation_le_one_iff u).mpr hu).trans_lt hv1
    have h2 : W₂.valuation v < W₂.valuation u := by
      rw [← ValuationSubring.valuation_le_one_iff, not_le] at hu2
      exact ((W₂.valuation_le_one_iff v).mpr hv).trans_lt hu2
    have h1' := W₁.valuation.map_add_eq_of_lt_right h1
    have h2' := W₂.valuation.map_add_eq_of_lt_left h2
    have hs : u + v ≠ 0 := by
      intro h
      rw [h, map_zero] at h1'
      exact hv0 ((map_eq_zero _).mp h1'.symm)
    refine ⟨u ^ 2 * (v / (u + v)), mul_mem (pow_mem hu 2) ?_,
      v ^ 2 * (u / (u + v)), mul_mem (pow_mem hv 2) ?_, by field_simp⟩
    · rw [← valuation_le_iff_div hs, h1']
    · rw [← valuation_le_iff_div hs, h2']
  change x ∈ W₁.toSubring ⊔ W₂.toSubring at hx
  rw [← Subring.closure_eq W₁.toSubring, ← Subring.closure_eq W₂.toSubring,
    ← Subring.closure_union] at hx
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact ⟨y, hy, 0, zero_mem _, by simp⟩
    · exact ⟨0, zero_mem _, y, hy, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hy
    obtain ⟨u', hu', v', hv', rfl⟩ := hz
    exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by ring⟩
  | neg y _ hy =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hy
    exact ⟨-u, neg_mem hu, -v, neg_mem hv, by ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hy
    obtain ⟨u', hu', v', hv', rfl⟩ := hz
    obtain ⟨a, ha, b, hb, hab⟩ := key u hu v' hv'
    obtain ⟨c, hc, d, hd, hcd⟩ := key u' hu' v hv
    exact ⟨u * u' + a + c, add_mem (add_mem (mul_mem hu hu') ha) hc, v * v' + b + d,
      add_mem (add_mem (mul_mem hv hv') hb) hd, by linear_combination hab + hcd⟩

theorem stab_sup {σ : M ≃ₐ[K] M} (h₁ : Stab W₁ σ) (h₂ : Stab W₂ σ) : Stab (W₁ ⊔ W₂) σ := by
  have key : ∀ σ : M ≃ₐ[K] M, Stab W₁ σ → Stab W₂ σ → ∀ x ∈ W₁ ⊔ W₂, σ x ∈ W₁ ⊔ W₂ := by
    intro σ h₁ h₂ x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_eq_add_of_mem_sup hx
    rw [map_add]
    exact add_mem ((le_sup_left : W₁ ≤ W₁ ⊔ W₂) ((h₁ u).mpr hu))
      ((le_sup_right : W₂ ≤ W₁ ⊔ W₂) ((h₂ v).mpr hv))
  refine fun x => ⟨fun hx => ?_, key σ h₁ h₂ x⟩
  simpa [← AlgEquiv.mul_apply] using key σ⁻¹ h₁.inv h₂.inv _ hx

/-- `x` is a unit of `U`. -/
def IsUnitIn (U : ValuationSubring M) (x : M) : Prop := U.valuation x = 1

namespace IsUnitIn

variable {U : ValuationSubring M} {x y : M}

theorem ne_zero (h : IsUnitIn U x) : x ≠ 0 := by
  rintro rfl; simp [IsUnitIn] at h

theorem mem (h : IsUnitIn U x) : x ∈ U := U.mem_of_valuation_le_one _ (le_of_eq h)

theorem mul (h : IsUnitIn U x) (h' : IsUnitIn U y) : IsUnitIn U (x * y) := by
  simp only [IsUnitIn] at *; rw [map_mul, h, h', one_mul]

theorem inv (h : IsUnitIn U x) : IsUnitIn U x⁻¹ := by
  simp only [IsUnitIn] at *; rw [map_inv₀, h, inv_one]

theorem pow (h : IsUnitIn U x) (n : ℕ) : IsUnitIn U (x ^ n) := by
  simp only [IsUnitIn] at *; rw [map_pow, h, one_pow]

theorem prod {ι : Type*} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, IsUnitIn U (f i)) :
    IsUnitIn U (∏ i ∈ s, f i) := by
  rw [IsUnitIn, map_prod]; exact Finset.prod_eq_one h

theorem of_mem (h : x ∈ U) (h' : x⁻¹ ∈ U) (h0 : x ≠ 0) : IsUnitIn U x := by
  rw [← U.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr h0))] at h'
  exact le_antisymm h h'

theorem apply {σ : M ≃ₐ[K] M} (hσ : Stab U σ) (h : IsUnitIn U x) : IsUnitIn U (σ x) := by
  refine of_mem ((hσ x).mpr h.mem) ?_ (by simpa using h.ne_zero)
  rw [← map_inv₀]; exact (hσ _).mpr h.inv.mem

end IsUnitIn

/-- The product of the orbit of `z` is fixed by `σ`. -/
theorem apply_prod_orbit {σ : M ≃ₐ[K] M} {m : ℕ} {z : M} (hz : (σ ^ m) z = z) :
    σ (∏ i ∈ Finset.range m, (σ ^ i) z) = ∏ i ∈ Finset.range m, (σ ^ i) z := by
  by_cases h0 : z = 0
  · rcases m with - | m
    · simp
    · simp [h0]
  · have h1 := Finset.prod_range_succ (fun i => (σ ^ i) z) m
    rw [Finset.prod_range_succ', hz, pow_zero, AlgEquiv.one_apply] at h1
    rw [map_prod, ← mul_right_cancel₀ h0 h1]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_succ', AlgEquiv.mul_apply]

/-- Small units of `U` that are fixed by `σ`. -/
theorem exists_fixed_le [Algebra.IsAlgebraic K M] {W U : ValuationSubring M} {σ : M ≃ₐ[K] M}
    (hW : Stab W σ) (hU : Stab U σ) {t : M} (ht : IsUnitIn U t) (ht1 : W.valuation t < 1)
    {a : M} (ha : IsUnitIn U a) :
    ∃ θ, IsUnitIn U θ ∧ σ θ = θ ∧ W.valuation θ < 1 ∧ W.valuation θ ≤ W.valuation a := by
  obtain ⟨b, hb, hb1, hba⟩ : ∃ b, IsUnitIn U b ∧ W.valuation b < 1 ∧
      W.valuation b ≤ W.valuation a := by
    rcases lt_or_ge (W.valuation a) 1 with h | h
    · exact ⟨a, ha, h, le_rfl⟩
    · exact ⟨t, ht, ht1, ht1.le.trans h⟩
  obtain ⟨m, hm, hmb⟩ := exists_pow_apply_eq σ b
  have hle : W.valuation (∏ i ∈ Finset.range m, (σ ^ i) b) ≤ W.valuation b := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_eq_add_one, Finset.prod_range_succ', map_mul, pow_zero, AlgEquiv.one_apply,
      map_prod]
    exact mul_le_of_le_one_left' (Finset.prod_le_one fun i _ =>
      (((hW.pow (i + 1)).lt_one_iff b).mpr hb1).le)
  exact ⟨_, IsUnitIn.prod _ _ fun i _ => hb.apply (hU.pow i), apply_prod_orbit hmb,
    hle.trans_lt hb1, hle.trans hba⟩

/-- Finitely many elements of `U` become integral for `W` after multiplication by a unit of
`U`. -/
theorem exists_unit_mul_le {W U : ValuationSubring M} (hWU : W ≤ U) {ι : Type*} (s : Finset ι)
    (c : ι → M) (hc : ∀ i ∈ s, c i ∈ U) :
    ∃ k, IsUnitIn U k ∧ W.valuation k ≤ 1 ∧ ∀ i ∈ s, W.valuation (c i * k) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp [IsUnitIn], by simp, by simp⟩
  | insert i s _ ih =>
    obtain ⟨k, hk, hk1, hks⟩ := ih fun j hj => hc j (Finset.mem_insert_of_mem hj)
    obtain ⟨l, hl, hl1, hil⟩ : ∃ l, IsUnitIn U l ∧ W.valuation l ≤ 1 ∧
        W.valuation (c i * l) ≤ 1 := by
      by_cases h : c i ∈ W
      · exact ⟨1, by simp [IsUnitIn], by simp, by simpa using (W.valuation_le_one_iff _).mpr h⟩
      · have h0 : c i ≠ 0 := by rintro h0; exact h (h0 ▸ zero_mem _)
        have h1 := (W.mem_or_inv_mem (c i)).resolve_left h
        exact ⟨(c i)⁻¹, (IsUnitIn.of_mem (hc i (Finset.mem_insert_self i s)) (hWU h1) h0).inv,
          (W.valuation_le_one_iff _).mpr h1, by simp [h0]⟩
    refine ⟨k * l, hk.mul hl, by rw [map_mul]; exact mul_le_one' hk1 hl1, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_left_comm, map_mul]; exact mul_le_one' hk1 hil
    · rw [← mul_assoc, map_mul]; exact mul_le_one' (hks j hj) hl1

theorem exists_le_of_mem_sup {x : M} (hx : x ∈ W₁ ⊔ W₂) :
    ∃ v ∈ W₂, 1 ≤ W₁.valuation v ∧ W₁.valuation x ≤ W₁.valuation v := by
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_eq_add_of_mem_sup hx
  rw [← W₁.valuation_le_one_iff] at hu
  rcases le_or_gt (W₁.valuation v) 1 with h | h
  · exact ⟨1, one_mem _, by simp, by
      rw [map_one]; exact (W₁.valuation.map_add _ _).trans (max_le hu h)⟩
  · exact ⟨v, hv, h.le, (W₁.valuation.map_add _ _).trans (max_le (hu.trans h.le) le_rfl)⟩

/-- Approximation: there is an element that is close to `0` for `W₁` and close to `1` for
`W₂`. -/
theorem exists_approx {a b : M} (ha : IsUnitIn (W₁ ⊔ W₂) a) (hb : IsUnitIn (W₁ ⊔ W₂) b)
    (ha1 : W₁.valuation a < 1) (hb1 : W₂.valuation b < 1) :
    ∃ z, W₁.valuation z ≤ W₁.valuation a ∧ W₂.valuation (1 - z) ≤ W₂.valuation b := by
  obtain ⟨v, hv, hv1, hav⟩ := exists_le_of_mem_sup ha.inv.mem
  obtain ⟨u, hu, hu1, hbu⟩ := exists_le_of_mem_sup (W₁ := W₂) (W₂ := W₁) (x := b⁻¹)
    (by rw [sup_comm]; exact hb.inv.mem)
  rw [← W₁.valuation_le_one_iff] at hu
  rw [← W₂.valuation_le_one_iff] at hv
  have hv0 : W₁.valuation v ≠ 0 := (zero_lt_one.trans_le hv1).ne'
  have hu0 : W₂.valuation u ≠ 0 := (zero_lt_one.trans_le hu1).ne'
  have hv0' : v ≠ 0 := (map_ne_zero _).mp hv0
  have hu0' : u ≠ 0 := (map_ne_zero _).mp hu0
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  have h1 : W₁.valuation (u / v) ≤ W₁.valuation a := by
    rw [map_inv₀, inv_le_comm₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr ha0))
      (zero_lt_iff.mpr hv0)] at hav
    rw [map_div₀, div_eq_mul_inv]
    exact (mul_le_of_le_one_left' hu).trans hav
  have h2 : W₂.valuation (v / u) ≤ W₂.valuation b := by
    rw [map_inv₀, inv_le_comm₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hb0))
      (zero_lt_iff.mpr hu0)] at hbu
    rw [map_div₀, div_eq_mul_inv]
    exact (mul_le_of_le_one_left' hv).trans hbu
  have e1 : W₁.valuation (1 + u / v) = 1 := by
    rw [W₁.valuation.map_add_eq_of_lt_left (by rw [map_one]; exact h1.trans_lt ha1), map_one]
  have e2 : W₂.valuation (1 + v / u) = 1 := by
    rw [W₂.valuation.map_add_eq_of_lt_left (by rw [map_one]; exact h2.trans_lt hb1), map_one]
  have hs : 1 + u / v ≠ 0 := (map_ne_zero W₁.valuation).mp (by rw [e1]; exact one_ne_zero)
  have hs' : 1 + v / u ≠ 0 := (map_ne_zero W₂.valuation).mp (by rw [e2]; exact one_ne_zero)
  refine ⟨u / v / (1 + u / v), by rwa [map_div₀, e1, div_one], ?_⟩
  have : 1 - u / v / (1 + u / v) = v / u / (1 + v / u) := by
    have h3 : v + u ≠ 0 := by
      intro h; apply hs; field_simp; simpa using h
    have h4 : u + v ≠ 0 := by rwa [add_comm]
    field_simp
    ring
  rwa [this, map_div₀, e2, div_one]

/-- The approximation can be chosen in the fixed field of `σ`. -/
theorem exists_fixed_approx [Algebra.IsAlgebraic K M] {σ : M ≃ₐ[K] M} (h₁ : Stab W₁ σ)
    (h₂ : Stab W₂ σ) {a b : M} (ha : IsUnitIn (W₁ ⊔ W₂) a) (hb : IsUnitIn (W₁ ⊔ W₂) b)
    (ha1 : W₁.valuation a < 1) (hb1 : W₂.valuation b < 1) (hσa : σ a = a) (hσb : σ b = b) :
    ∃ z, σ z = z ∧ W₁.valuation z ≤ W₁.valuation a ∧
      W₂.valuation (1 - z) ≤ W₂.valuation b := by
  obtain ⟨z, hz1, hz2⟩ := exists_approx ha hb ha1 hb1
  obtain ⟨m, hm, hmz⟩ := exists_pow_apply_eq σ z
  have hpow : ∀ {c : M}, σ c = c → ∀ i : ℕ, (σ ^ i) c = c := by
    intro c hc i
    induction i with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hc, ih]
  have h1 : ∀ i, W₁.valuation ((σ ^ i) z) ≤ W₁.valuation a := fun i => by
    rw [← hpow hσa i]; exact ((h₁.pow i).le_iff _ _).mpr hz1
  have h2 : ∀ i, W₂.valuation (1 - (σ ^ i) z) ≤ W₂.valuation b := fun i => by
    have := ((h₂.pow i).le_iff _ _).mpr hz2
    rwa [map_sub, map_one, hpow hσb i] at this
  refine ⟨_, apply_prod_orbit hmz, ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_eq_add_one, Finset.prod_range_succ, map_mul, map_prod]
    exact (mul_le_of_le_one_left' (Finset.prod_le_one fun i _ => (h1 i).trans ha1.le)).trans
      (h1 n)
  · clear hmz hm
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      set P := ∏ i ∈ Finset.range n, (σ ^ i) z
      have h3 : 1 - P * (σ ^ n) z = (1 - P) * (σ ^ n) z + (1 - (σ ^ n) z) := by ring
      have h4 : W₂.valuation ((σ ^ n) z) ≤ 1 := by
        have : (σ ^ n) z = 1 - (1 - (σ ^ n) z) := by ring
        rw [this]
        exact (W₂.valuation.map_sub _ _).trans (max_le (by simp) ((h2 n).trans hb1.le))
      rw [h3]
      refine (W₂.valuation.map_add _ _).trans (max_le ?_ (h2 n))
      rw [map_mul]
      exact (mul_le_of_le_one_right' h4).trans ih

/-- If the value of a split monic polynomial of degree `m` at `x` is small, then `x` is close to
a root. -/
theorem exists_root_close {W : ValuationSubring M} [IsAlgClosed M] {g : M[X]} (hg : g.Monic)
    {x θ : M} (h : W.valuation (g.eval x) < W.valuation θ ^ g.natDegree) :
    ∃ r ∈ g.roots, W.valuation (x - r) < W.valuation θ := by
  by_contra! hcon
  have hs := IsAlgClosed.splits g
  have h1 : g.eval x = (g.roots.map fun r => x - r).prod := by
    conv_lhs => rw [hs.eq_prod_roots, hg.leadingCoeff, C_1, one_mul]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  rw [h1, map_multiset_prod, Multiset.map_map, hs.natDegree_eq_card_roots,
    ← Multiset.card_map (fun r => W.valuation (x - r))] at h
  refine absurd h (not_lt.mpr (Multiset.pow_card_le_prod fun y hy => ?_))
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact hcon r hr

/-- **F. K. Schmidt's theorem**, for one automorphism: if `σ` preserves two valuation rings `W₁`
and `W₂` of the algebraically closed field `M`, neither of which contains the other, then `σ`
acts trivially on the residue field of `W₁ ⊔ W₂`. -/
theorem inert_sup [IsAlgClosed M] [Algebra.IsAlgebraic K M] {σ : M ≃ₐ[K] M}
    (h₁ : Stab W₁ σ) (h₂ : Stab W₂ σ) (h12 : ¬ W₁ ≤ W₂) (h21 : ¬ W₂ ≤ W₁) :
    Inert (W₁ ⊔ W₂) σ := by
  classical
  set U := W₁ ⊔ W₂ with hUdef
  have hU : Stab U σ := stab_sup h₁ h₂
  have hW₁ : W₁ ≤ U := le_sup_left
  have hW₂ : W₂ ≤ U := le_sup_right
  -- a unit of `U` that is small for `W₁` and whose inverse is small for `W₂`
  obtain ⟨t₀, ht₀, ht1, ht2⟩ : ∃ t, IsUnitIn U t ∧ W₁.valuation t < 1 ∧
      W₂.valuation t⁻¹ < 1 := by
    obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.mp h12
    obtain ⟨b, hb, hb'⟩ := SetLike.not_le_iff_exists.mp h21
    have ha0 : a ≠ 0 := by rintro rfl; exact ha' (zero_mem _)
    have hb0 : b ≠ 0 := by rintro rfl; exact hb' (zero_mem _)
    rw [← ValuationSubring.valuation_le_one_iff] at ha hb ha' hb'
    rw [not_le] at ha' hb'
    have e1 : W₁.valuation (a / b) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hb')]; exact ha.trans_lt hb'
    have e2 : W₂.valuation (a / b)⁻¹ < 1 := by
      rw [inv_div, map_div₀, div_lt_one₀ (zero_lt_one.trans ha')]; exact hb.trans_lt ha'
    exact ⟨a / b, IsUnitIn.of_mem (hW₁ (W₁.mem_of_valuation_le_one _ e1.le))
      (hW₂ (W₂.mem_of_valuation_le_one _ e2.le)) (div_ne_zero ha0 hb0), e1, e2⟩
  intro x hx
  by_contra hcon
  have hδ : IsUnitIn U (σ x - x) :=
    le_antisymm ((U.valuation_le_one_iff _).mpr (sub_mem ((hU x).mpr hx) hx)) (not_lt.mp hcon)
  obtain ⟨m, hm, hmx⟩ := exists_pow_apply_eq σ x
  obtain ⟨θ, hθ, hσθ, hθ1, hθδ⟩ := exists_fixed_le h₁ hU ht₀ ht1 hδ
  obtain ⟨t, ht, hσt, htlt, -⟩ := exists_fixed_le h₂ hU ht₀.inv ht2 ht₀.inv
  -- the two polynomials
  let f : M[X] := ∏ i ∈ Finset.range m, (X - C ((σ ^ i) x))
  let h : M[X] := ∏ j ∈ Finset.range m, (X - C (t ^ j))
  have hfm : f.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hhm : h.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hfd : f.natDegree = m := by simp [f, natDegree_prod_of_monic, monic_X_sub_C]
  have hhd : h.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hfx : f.eval x = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hm) (by simp)
  have hht : ∀ j ∈ Finset.range m, h.eval (t ^ j) = 0 := fun j hj => by
    rw [eval_prod]
    exact Finset.prod_eq_zero hj (by simp)
  have hfU : ∀ j ∈ Finset.range m, f.eval (t ^ j) ∈ U := fun j _ => by
    rw [eval_prod]
    exact prod_mem fun i _ => by
      simpa using sub_mem (ht.pow j).mem (((hU.pow i) x).mpr hx)
  have hhU : h.eval x ∈ U := by
    rw [eval_prod]
    exact prod_mem fun i _ => by simpa using sub_mem hx (ht.pow i).mem
  -- the precision
  obtain ⟨k₁, hk₁, -, hk₁'⟩ := exists_unit_mul_le hW₁ {()} (fun _ => h.eval x) (by simpa using hhU)
  obtain ⟨k₂, hk₂, -, hk₂'⟩ := exists_unit_mul_le hW₂ (Finset.range m) (fun j => f.eval (t ^ j)) hfU
  obtain ⟨ε₁, hε₁, hσε₁, hε₁1, hε₁'⟩ := exists_fixed_le h₁ hU ht₀ ht1
    (((hθ.pow m).mul ht₀).mul hk₁)
  obtain ⟨ε₂, hε₂, hσε₂, hε₂1, hε₂'⟩ := exists_fixed_le h₂ hU ht₀.inv ht2
    ((((ht.pow m).pow m).mul ht).mul hk₂)
  obtain ⟨N, hσN, hN1, hN2⟩ := exists_fixed_approx h₁ h₂ hε₁ hε₂ hε₁1 hε₂1 hσε₁ hσε₂
  -- the polynomial `g`
  let g : M[X] := f + C N * (h - f)
  have hdeg : (C N * (h - f)).degree < f.degree := by
    refine (by rw [← smul_eq_C_mul]; exact degree_smul_le _ _ :
      (C N * (h - f)).degree ≤ (h - f).degree).trans_lt ?_
    have := degree_sub_lt_left (p := h) (q := f) (by
      rw [degree_eq_natDegree hhm.ne_zero, degree_eq_natDegree hfm.ne_zero, hfd, hhd])
      hhm.ne_zero (by rw [hhm.leadingCoeff, hfm.leadingCoeff])
    rwa [degree_eq_natDegree hhm.ne_zero, hhd, ← hfd, ← degree_eq_natDegree hfm.ne_zero] at this
  have hgm : g.Monic := hfm.add_of_left hdeg
  have hgd : g.natDegree = m := by rw [natDegree_add_eq_left_of_degree_lt hdeg, hfd]
  have hgx : g.eval x = N * h.eval x := by simp [g, hfx]
  have hgt : ∀ j ∈ Finset.range m, g.eval (t ^ j) = (1 - N) * f.eval (t ^ j) := fun j hj => by
    simp [g, hht j hj]; ring
  -- `σ` permutes the roots of `g`
  have hfσ : f.map (σ : M →+* M) = f := by
    have h1 := Finset.prod_range_succ (fun i => X - C ((σ ^ i) x)) m
    rw [Finset.prod_range_succ', hmx, pow_zero, AlgEquiv.one_apply] at h1
    simp only [f, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    rw [← mul_right_cancel₀ (X_sub_C_ne_zero x) h1]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_succ', AlgEquiv.mul_apply]; rfl
  have hhσ : h.map (σ : M →+* M) = h := by
    simp only [h, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    exact Finset.prod_congr rfl fun i _ => by
      rw [map_pow]; congr 3
  have hgσ : g.map (σ : M →+* M) = g := by
    simp only [g, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C, hfσ, hhσ]
    congr 3
  have hσroot : ∀ r ∈ g.roots, σ r ∈ g.roots := fun r hr => by
    rw [mem_roots hgm.ne_zero, IsRoot] at hr ⊢
    have h1 := eval_map_apply (σ : M →+* M) r (p := g)
    rw [hgσ, hr, map_zero] at h1
    exact h1
  -- roots close to `t ^ j`
  have ht0 : W₂.valuation t ≠ 0 := (map_ne_zero _).mpr ht.ne_zero
  have hrj : ∀ j : Fin m, ∃ r ∈ g.roots, W₂.valuation (t ^ (j : ℕ) - r) <
      W₂.valuation (t ^ m) := fun j => by
    have hj := Finset.mem_range.mpr j.2
    refine exists_root_close hgm ?_
    rw [hgt _ hj, hgd, map_mul]
    have h1 := mul_le_mul' (hN2.trans hε₂') (le_refl (W₂.valuation (f.eval (t ^ (j : ℕ)))))
    refine h1.trans_lt ?_
    rw [← map_mul, show (t ^ m) ^ m * t * k₂ * f.eval (t ^ (j : ℕ)) =
      (t ^ m) ^ m * (t * (f.eval (t ^ (j : ℕ)) * k₂)) by ring, map_mul, map_mul W₂.valuation t,
      ← map_pow]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((map_ne_zero _).mpr
      (pow_ne_zero _ (pow_ne_zero _ ht.ne_zero)))) ?_
    exact (mul_le_of_le_one_right' (hk₂' _ hj)).trans_lt htlt
  choose r hr hrt using hrj
  -- distinct powers of `t` are far apart
  have hfar : ∀ i j : Fin m, W₂.valuation (t ^ (i : ℕ) - t ^ (j : ℕ)) < W₂.valuation (t ^ m) →
      i = j := by
    have aux : ∀ i j : Fin m, i < j →
        W₂.valuation (t ^ m) ≤ W₂.valuation (t ^ (i : ℕ) - t ^ (j : ℕ)) := by
      intro i j hij
      have hij' : (i : ℕ) < j := hij
      rw [W₂.valuation.map_sub_eq_of_lt_left, map_pow, map_pow]
      · exact pow_le_pow_right_of_le_one' htlt.le i.2.le
      · rw [map_pow, map_pow]
        exact pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr ht0) htlt hij'
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (not_lt.mpr (aux i j h))
    · exact h
    · rw [Valuation.map_sub_swap] at hij
      exact absurd hij (not_lt.mpr (aux j i h))
  have hclose : ∀ (i j : Fin m) (y : M), W₂.valuation (t ^ (i : ℕ) - y) < W₂.valuation (t ^ m) →
      W₂.valuation (t ^ (j : ℕ) - y) < W₂.valuation (t ^ m) → i = j := fun i j y hi hj => by
    refine hfar i j ?_
    have := W₂.valuation.map_sub_lt hi hj
    simpa using this
  have hrinj : Function.Injective r := fun i j hij => hclose i j (r i) (hrt i) (hij ▸ hrt j)
  have hrsurj : ∀ y ∈ g.roots, ∃ j, r j = y := by
    have h1 : Finset.univ.image r = g.roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        exact Multiset.mem_toFinset.mpr (hr j)
      · rw [Finset.card_image_of_injective _ hrinj, Finset.card_univ, Fintype.card_fin]
        exact (Multiset.toFinset_card_le _).trans ((card_roots' g).trans hgd.le)
    intro y hy
    have := h1 ▸ Multiset.mem_toFinset.mpr hy
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp this
    exact ⟨j, hj⟩
  have hfix : ∀ y ∈ g.roots, σ y = y := by
    intro y hy
    obtain ⟨j, rfl⟩ := hrsurj y hy
    obtain ⟨k, hk⟩ := hrsurj _ (hσroot _ hy)
    have h1 := (h₂.lt_iff _ _).mpr (hrt j)
    rw [map_sub, map_pow, map_pow, hσt, ← hk] at h1
    rw [← hk, hclose j k _ h1 (hrt k)]
  -- conclusion
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ g.roots, W₁.valuation (x - y) < W₁.valuation θ := by
    refine exists_root_close hgm ?_
    rw [hgx, hgd, map_mul]
    have h1 := mul_le_mul' (hN1.trans hε₁') (le_refl (W₁.valuation (h.eval x)))
    refine h1.trans_lt ?_
    rw [← map_mul, show θ ^ m * t₀ * k₁ * h.eval x = θ ^ m * (t₀ * (h.eval x * k₁)) by ring,
      map_mul, map_mul W₁.valuation t₀, ← map_pow]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((map_ne_zero _).mpr
      (pow_ne_zero _ hθ.ne_zero))) ?_
    exact (mul_le_of_le_one_right' (by simpa using hk₁')).trans_lt ht1
  have h1 := (h₁.lt_iff _ _).mpr hxy
  rw [map_sub, hfix y hy, hσθ] at h1
  have h2 := W₁.valuation.map_sub_lt h1 hxy
  rw [sub_sub_sub_cancel_right] at h2
  exact absurd hθδ (not_le.mpr h2)

end Sup

end SectionConjecture.Standard.IndependentValuations
