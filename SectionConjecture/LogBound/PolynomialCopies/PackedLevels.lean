import SectionConjecture.LogBound.PolynomialFrames.Input

/-!
# Filtration levels of the packed polynomial inputs

The scalar change with multiplier two acts diagonally. Comparing the
eigenspaces of this action verifies the index of each coefficient
after packing all polynomial inputs in one larger polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PolynomialCopies

open OAI.NumberTheory.Transcendence PolyAction Matrix
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

private theorem two_pow_inj {m n : ℕ} (e : (2 : ℂ) ^ m = 2 ^ n) : m = n := by
  have h : (2 : ℕ) ^ m = 2 ^ n := by exact_mod_cast e
  exact (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective h

set_option maxHeartbeats 400000 in
private theorem injective_levels {I P J : Type}
    (L : (I → P → ℂ) →ₗ[ℂ] (J → ℂ)) (inj : Function.Injective L)
    (a : P → ℕ) (b : J → ℕ) (B : ℕ) (le : ∀ p, a p ≤ B)
    (scale : ∀ D j, L (fun i p => (2 : ℂ) ^ a p * D i p) j = 2 ^ b j * L D j)
    (D : I → P → ℂ) (k : ℤ) :
    (∀ j, (b j : ℤ) < k → L D j = 0) ↔ ∀ i p, (a p : ℤ) < k → D i p = 0 := by
  let part := fun n : ℕ => fun i p => if a p = n then D i p else 0
  have total : ∑ n ∈ Finset.range (B + 1), part n = D := by
    funext i p
    simp [Finset.sum_apply, part, Nat.lt_succ_of_le (le p), le p]
  have off (n : ℕ) (j : J) (ne : n ≠ b j) : L (part n) j = 0 := by
    have e : (fun i p => (2 : ℂ) ^ a p * part n i p) = (2 : ℂ) ^ n • part n := by
      funext i p
      by_cases h : a p = n <;> simp [part, h]
    have eq := scale (part n) j
    rw [e, map_smul, Pi.smul_apply, smul_eq_mul] at eq
    exact (mul_eq_zero.mp (show ((2 : ℂ) ^ n - 2 ^ b j) * L (part n) j = 0 by
      rw [sub_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr (fun h => ne (two_pow_inj h)))
  have at_level (n : ℕ) (hn : n ≤ B) (j : J) (hj : b j = n) : L D j = L (part n) j := by
    calc
      L D j = L (∑ m ∈ Finset.range (B + 1), part m) j := by rw [total]
      _ = L (part n) j := by
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
          (fun m _ hm => off m j (by rwa [hj]))
  constructor
  · intro h i p hp
    have hz : part (a p) = 0 := by
      apply inj
      rw [map_zero]
      funext j
      by_cases hj : b j = a p
      · rw [← at_level (a p) (le p) j hj]
        exact h j (by rwa [hj])
      · exact off _ j (Ne.symm hj)
    simpa [part] using congrFun (congrFun hz i) p
  · intro h j hj
    calc
      L D j = L (∑ n ∈ Finset.range (B + 1), part n) j := by rw [total]
      _ = 0 := by
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hn : n = b j
        · have hz : part n = 0 := by
            funext i p
            by_cases hp : a p = n
            · simp only [part, hp, if_true]
              exact h i p (by rwa [hp, hn])
            · simp [part, hp]
          rw [hz, map_zero] <;> rfl
        · exact off n j hn

variable {I : Type} [Fintype I] [DecidableEq I] (s : Shape) (h : 1 < s.D) (y : s.Y)

/-- The auxiliary degree added by packing cancels exactly the one
unit removed from the level of the polynomial input. -/
theorem pack_levels (D : I → s.Pin → ℂ) (k : ℤ) :
    (∀ j : (model s h y I).Pin, (((model s h y I).D + j.val.degree : ℕ) : ℤ) < k →
      pack y D j = 0) ↔
    ∀ i (p : s.Pin), ((s.D + p.val.degree : ℕ) : ℤ) < k → D i p = 0 := by
  refine injective_levels (pack y) (faithful y) (fun p : s.Pin => s.D + p.val.degree)
    (fun j : (model s h y I).Pin => (model s h y I).D + j.val.degree) s.R
    (fun p => s.level_le (.inr p)) ?_ D k
  intro V j
  let χ : ℂˣ := Units.mk0 2 (by norm_num)
  have ht := congrFun (PolynomialFrames.translated s h y (0 : s.S → ℂ) V χ 0) (.inr j)
  have hp : PolynomialFrames.pins s V χ 0 =
      fun i p => (2 : ℂ) ^ (s.D + p.val.degree) * V i p := by
    funext i p
    change (2 : ℂ) ^ (s.D + p.val.degree) * (center s.d (0 : s.Y → ℂ) *ᵥ V i) p = _
    rw [center_zero, one_mulVec]
  rw [hp] at ht
  unfold TorusActions.input at ht
  rw [Shape.inMat_zero, one_mulVec] at ht
  exact ht.symm

end SectionConjecture.LogBound.PolynomialCopies
