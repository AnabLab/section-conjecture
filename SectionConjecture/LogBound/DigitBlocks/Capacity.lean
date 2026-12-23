import SectionConjecture.LogBound.DigitBlocks.Coefficients
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A fixed number of short intervals

Section 16 (`sec:merge`) and (12.2) (`eq:scales`). The value
of ε in the short translation is λ₀ as in `Stages.level`.
Choose the number of intervals from the band and ε before fixing
a comparison time. The same choice then works at every sufficiently
large scale.
-/

open Filter Topology

namespace SectionConjecture.LogBound.DigitBlocks

noncomputable section

namespace Even

variable {ε W : ℝ}

/-- Use `budget W ε + 1` intervals, allowing a factor two for
the floor in the short translation. -/
def budget (W ε : ℝ) : ℕ := ⌈2 * W / ε⌉₊

/-- The total capacity covers every band of the given width. -/
theorem capacity (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ b : ℕ, b * Real.log 2 ≤ W * Real.log k →
      b ≤ (budget W ε + 1) * ⌊ε * Real.logb 2 k⌋₊ := by
  have ht : Tendsto (fun k : ℕ => ε * Real.logb 2 k) atTop atTop :=
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hε
  filter_upwards [ht.eventually_ge_atTop 2] with k hk b hb
  have hb' : (b : ℝ) ≤ W * Real.logb 2 k := by
    rw [Real.logb, ← mul_div_assoc]
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hb
  have hy : 0 ≤ Real.logb 2 k := nonneg_of_mul_nonneg_right (by linarith : 0 ≤
    ε * Real.logb 2 k) hε
  have hm : ε * Real.logb 2 k ≤ 2 * ⌊ε * Real.logb 2 k⌋₊ := by
    linarith [Nat.lt_floor_add_one (ε * Real.logb 2 k)]
  have hn : 2 * W ≤ ((budget W ε : ℝ) + 1) * ε :=
    (div_le_iff₀ hε).mp ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
  have hf := mul_le_mul_of_nonneg_right hn hy
  have hg := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (budget W ε : ℝ) + 1)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linarith

end Even

namespace Coefficients

variable {h d N : ℕ} (p : Coefficients h d) [Finite p.A]

/-- A single polynomial evaluation quotient bounds the bit length,
regardless of the rank and size of the presentation kernel. -/
theorem bits_le : 2 ^ p.bits ≤ Nat.card p.A := by
  have hq := (DigitBlocks.onto (origin h d) p.bits).comp p.surj
  rw [← Nat.card_zmod (2 ^ p.bits)]
  exact (Nat.card_le_card_of_surjective _ hq).trans
    (Nat.card_le_card_of_injective _ (p.displayed.subtype_injective.comp
      p.project.ker.subtype_injective))

/-- Use the square of the register label for the arithmetic scale. -/
theorem bits_log {w : ℕ} (hw : Nat.card p.A ≤ w ^ N) :
    p.bits * Real.log 2 ≤ (N / 2 : ℝ) * Real.log ((w ^ 2 : ℕ) : ℝ) := by
  have ha : (2 : ℝ) ^ p.bits ≤ (w : ℝ) ^ N := by exact_mod_cast p.bits_le.trans hw
  have hg := Real.log_le_log (by positivity) ha
  rw [Real.log_pow, Real.log_pow] at hg
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  linarith

variable {ε : ℝ} {k w : ℕ → ℕ} {l : Filter ℕ}

/-- One fixed interval count from the register exponent and ε.
In particular no additional estimate on the quotient is needed.
The conclusion is simultaneous over all intervals and requests. -/
theorem short (P : ℕ → Coefficients h d) (hf : ∀ᶠ j in l, Finite (P (w j)).A)
    (hε : 0 < ε) (hk : Tendsto k l atTop) (sq : ∀ᶠ j in l, k j = w j ^ 2)
    (hw : ∀ᶠ j in l, Nat.card (P (w j)).A ≤ w j ^ N) :
    ∀ᶠ j in l, ∀ ν : Request h d, ∀ i,
      ((P (w j)).layout (Even.budget (N / 2) ε) ν).display.width i ≤
        ⌊ε * Real.logb 2 (k j)⌋₊ := by
  filter_upwards [hk.eventually (Even.capacity (W := N / 2) hε), sq, hw, hf] with j hj hs hb hfin
  have h := (P (w j)).bits_log hb
  rw [← hs] at h
  exact (P (w j)).width_le (hj _ h)

end Coefficients

end
end SectionConjecture.LogBound.DigitBlocks
