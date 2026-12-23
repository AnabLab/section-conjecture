import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# A norm from simultaneous valuation bounds

Take the least integral power that clears the denominators at every valuation.
This retains the exact bounds at the powers of the residue prime.
-/

namespace SectionConjecture.Phase2

/-- A uniformly bounded family of valuations with `p` a nonunit defines a ring
norm, as used for closed collars in `lem:etale-collars` of *The p-adic section
conjecture*. A nonzero element has norm `p ^ n` for the least integer `n` such
that multiplying by `p ^ n` makes it integral at every valuation in the family. -/
theorem exists_ringNorm_iff_valuation_bounds {M : Type*} [Field M] [CharZero M]
    (R : Subring M) (S : Set (ValuationSubring M)) (hs : S.Nonempty)
    (p : ℕ) [Fact p.Prime] (hp : ∀ V ∈ S, (p : M)⁻¹ ∉ V)
    (hb : ∀ x : R, ∃ n : ℕ, ∀ V ∈ S, (p : M) ^ n * (x : M) ∈ V)
    (hinv : ∀ V ∈ S, ∀ z : M, ∃ n : ℕ, (p : M) ^ n * z ∈ V) :
    ∃ N : RingNorm R, ∀ (x : R) (n : ℤ),
      N x ≤ (p : ℝ) ^ n ↔ ∀ V ∈ S, V.valuation (x : M) ≤ V.valuation (p : M) ^ (-n) := by
  classical
  have hp0 : (p : M) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpR : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpRpos : 0 < (p : ℝ) := zero_lt_one.trans hpR
  have hvp (V : ValuationSubring M) : 0 < V.valuation (p : M) :=
    zero_lt_iff.mpr ((V.valuation.ne_zero_iff).mpr hp0)
  have hvp1 (V : ValuationSubring M) (hV : V ∈ S) : V.valuation (p : M) < 1 := by
    apply lt_of_not_ge
    intro h
    apply hp V hV
    exact (V.valuation_le_one_iff _).mp (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
  let admissible (x : M) (n : ℤ) := ∀ V ∈ S, V.valuation x ≤ V.valuation (p : M) ^ (-n)
  have hadm (x : M) (n : ℤ) (V : ValuationSubring M) :
      (p : M) ^ n * x ∈ V ↔ V.valuation x ≤ V.valuation (p : M) ^ (-n) := by
    rw [← V.valuation_le_one_iff, map_mul, map_zpow₀, zpow_neg]
    simpa only [inv_inv] using
      (inv_mul_le_one₀ (inv_pos.mpr (zpow_pos (hvp V) n)) (b := V.valuation x))
  have hupper {x : M} {n m : ℤ} (hx : admissible x n) (hnm : n ≤ m) : admissible x m :=
    fun V hV ↦ (hx V hV).trans
      (zpow_le_zpow_right_of_le_one₀ (hvp V) (hvp1 V hV).le (neg_le_neg hnm))
  have hleast (x : R) (hx : x ≠ 0) : ∃ n : ℤ, admissible x n ∧
      ∀ m : ℤ, admissible x m → n ≤ m := by
    apply Int.exists_least_of_bdd
    · obtain ⟨V, hV⟩ := hs
      obtain ⟨m, hm⟩ := hinv V hV (x : M)⁻¹
      have hx0 : (x : M) ≠ 0 := by exact_mod_cast hx
      have hm' := (hadm (x : M)⁻¹ (m : ℤ) V).mp (by simpa only [zpow_natCast] using hm)
      refine ⟨-(m : ℤ), fun n hn ↦ ?_⟩
      have h : (1 : V.ValueGroup) ≤ V.valuation (p : M) ^ (-n + -(m : ℤ)) := by
        rw [zpow_add₀ (hvp V).ne']
        calc
          1 = V.valuation (x : M) * V.valuation ((x : M)⁻¹) := by
            rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
          _ ≤ _ := mul_le_mul' (hn V hV) hm'
      have hn' := (one_le_zpow_iff_right_of_lt_one₀ (hvp V) (hvp1 V hV)).mp h
      omega
    · obtain ⟨n, hn⟩ := hb x
      exact ⟨n, fun V hV ↦ (hadm x n V).mp (by simpa only [zpow_natCast] using hn V hV)⟩
  choose b hb₁ hb₂ using hleast
  let f (x : R) : ℝ := if hx : x = 0 then 0 else (p : ℝ) ^ b x hx
  have hf0 : f 0 = 0 := dite_eq_left rfl
  have hf (x : R) (hx : x ≠ 0) : f x = (p : ℝ) ^ b x hx := dite_eq_right hx
  have hf_nonneg (x : R) : 0 ≤ f x := by
    by_cases hx : x = 0
    · simpa only [hx, hf0] using (le_refl (0 : ℝ))
    · rw [hf x hx]
      exact (zpow_pos hpRpos _).le
  have hball (x : R) (n : ℤ) : f x ≤ (p : ℝ) ^ n ↔ admissible x n := by
    by_cases hx : x = 0
    · subst x
      simp only [hf0, Subring.coe_zero, admissible, map_zero]
      exact iff_of_true (zpow_pos hpRpos _).le fun V _ ↦ (zpow_pos (hvp V) _).le
    · rw [hf x hx, zpow_le_zpow_iff_right₀ hpR]
      exact ⟨hupper (hb₁ x hx), hb₂ x hx n⟩
  let N : RingNorm R :=
    { toFun := f
      map_zero' := hf0
      add_le' := fun x y ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · rw [zero_add, hf0, zero_add]
        rcases eq_or_ne y 0 with rfl | hy
        · rw [add_zero, hf0, add_zero]
        let n := max (b x hx) (b y hy)
        have hnx := hupper (hb₁ x hx) (le_max_left (b x hx) (b y hy))
        have hny := hupper (hb₁ y hy) (le_max_right (b x hx) (b y hy))
        have hxy : admissible ((x + y : R) : M) n := fun V hV ↦
          (map_add_le_max V.valuation _ _).trans (max_le (hnx V hV) (hny V hV))
        calc
          f (x + y) ≤ (p : ℝ) ^ n := (hball _ _).mpr hxy
          _ = max (f x) (f y) := by
            rw [hf x hx, hf y hy]
            exact (zpow_right_strictMono₀ hpR).monotone.map_max
          _ ≤ f x + f y := max_le (le_add_of_nonneg_right (hf_nonneg y))
            (le_add_of_nonneg_left (hf_nonneg x))
      neg' := fun x ↦ by
        by_cases hx : x = 0
        · simp only [hx, neg_zero]
        have hnx := neg_ne_zero.mpr hx
        rw [hf (-x) hnx, hf x hx]
        congr 1
        apply le_antisymm
        · apply hb₂ (-x) hnx
          simpa only [admissible, Subring.coe_neg, Valuation.map_neg] using hb₁ x hx
        · apply hb₂ x hx
          simpa only [admissible, Subring.coe_neg, Valuation.map_neg] using hb₁ (-x) hnx
      mul_le' := fun x y ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · rw [zero_mul, hf0, zero_mul]
        rcases eq_or_ne y 0 with rfl | hy
        · rw [mul_zero, hf0, mul_zero]
        rw [hf x hx, hf y hy, ← zpow_add₀ hpRpos.ne']
        apply (hball _ _).mpr
        intro V hV
        rw [Subring.coe_mul, map_mul, show -(b x hx + b y hy) = -b x hx + -b y hy by omega,
          zpow_add₀ (hvp V).ne']
        exact mul_le_mul' (hb₁ x hx V hV) (hb₁ y hy V hV)
      eq_zero_of_map_eq_zero' := fun x h ↦ by
        by_contra hx
        exact (zpow_pos hpRpos (b x hx)).ne' ((hf x hx).symm.trans h) }
  exact ⟨N, hball⟩

end SectionConjecture.Phase2
