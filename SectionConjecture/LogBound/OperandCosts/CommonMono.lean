import SectionConjecture.LogBound.OperandCosts.Depths

/-!
# The ordinary depth test is monotone in the growth

Trmean 190–222. A larger growth `g` only weakens the numerical ordinary test: the
terminal offset may be larger, each required depth is smaller and the right side
`5 * g * A.S l` is larger. So one common growth can serve all operands at once.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandCosts

open OperandLetters PriceRows MarkedCatalogue CostedLists SignedSamples OperandSheets
open Scales PriceBounds

attribute [local instance] Banks.finite Banks.field Banks.number

variable {D : Design} {h o m : ℕ} {k : ℝ} {b j : ℕ}
    {A : Banks D h o} {F H s g g' C₁ C₂ : ℝ}
    {c : Cutoffs k (Flags.Amplitude.dyadic m) b j}

namespace Parts

/-- The same budgets with a larger growth. -/
def ofLE (q : Parts A F H g C₁ C₂ c) (hH : 0 ≤ H) (hk : 0 < k) (hg : g ≤ g') :
    Parts A F H g' C₁ C₂ c where
  point := q.point
  seed := q.seed
  last := q.last
  count := q.count
  budget := q.budget
  moving := q.moving
  fixed := q.fixed
  terminal := by
    have h₁ : 0 ≤ 2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving) := by
      have : (1 : ℝ) ≤ 2 * 2 ^ c.moving := by
        have := one_le_pow₀ (one_le_two (α := ℝ)) (n := c.moving)
        linarith
      have := Real.log_nonneg this
      positivity
    have h₂ : 0 ≤ (1 + 2 ^ c.taylor) * k := by positivity
    calc q.last.offset ≤ _ := q.terminal
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hg h₁) (mul_le_mul_of_nonneg_right hg h₂)

theorem required_ofLE (q : Parts A F H g C₁ C₂ c) (hH : 0 ≤ H) (hk : 0 < k) (hg : g ≤ g')
    (hg₀ : 0 < g) {P : ℝ} (hP : 0 < P) (l : A.L) :
    (q.ofLE hH hk hg).required P l ≤ q.required P l := by
  unfold required
  refine max_le (le_max_left _ _) ?_
  change q.total l / (g' * P) ≤ _
  rcases le_or_gt 0 (q.total l) with ht | ht
  · exact (div_le_div_of_nonneg_left ht (by positivity) (by gcongr)).trans (le_max_right _ _)
  · exact (div_neg_of_neg_of_pos ht (by nlinarith)).le.trans (zero_le_one.trans
      (le_max_left _ _))

end Parts

/-- **The ordinary test survives a larger growth.** -/
theorem Common.mono (hc : Common A F H s g C₁ C₂ c) (hH : 0 < H) (hk : 0 < k) (hg₀ : 0 < g)
    (hg : g ≤ g') : Common A F H s g' C₁ C₂ c := by
  obtain ⟨q, hq⟩ := hc
  refine ⟨q.ofLE hH.le hk hg, fun l => ?_⟩
  have hks : 0 < k ^ s := Real.rpow_pos_of_pos hk s
  have h1 : 1 ≤ q.required H l := le_max_left _ _
  have hS : 0 ≤ A.S l := by
    have : 0 < 5 * g * A.S l := lt_of_lt_of_le (by nlinarith) (hq l)
    nlinarith
  calc (q.ofLE hH.le hk hg).required H l * k ^ s ≤ q.required H l * k ^ s :=
        mul_le_mul_of_nonneg_right (q.required_ofLE hH.le hk hg hg₀ hH l) hks.le
    _ ≤ 5 * g * A.S l := hq l
    _ ≤ 5 * g' * A.S l := by gcongr

end SectionConjecture.LogBound.OperandCosts
end
