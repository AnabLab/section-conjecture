import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Order.Monotone.Basic

/-!
# Evenly spaced digit intervals

Section 16 (`sec:merge`), Lemma 16.1 (`lem:slot`). Use
`s+1` intervals for all scales, with each width bounded by
the available short translation once the total capacity suffices.
-/

namespace SectionConjecture.LogBound.DigitBlocks

variable {s b : ℕ}

namespace Even

/-- Integer part of the proportional cut, including both endpoints. -/
def cut (s b i : ℕ) : ℕ := i * b / (s + 1)

/-- The first interval starts with the least significant digit. -/
theorem start (s b : ℕ) : cut s b 0 = 0 := by simp [cut]

/-- The end of interval number `s` exhausts the digits. -/
theorem last (s b : ℕ) : cut s b (s + 1) = b :=
  Nat.mul_div_cancel_left _ (Nat.succ_pos s)

/-- Monotonicity holds even on the initial scales with repeated cuts. -/
theorem up (s b : ℕ) : Monotone (cut s b) :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- A lower bound independent of the interval. -/
theorem lower (s b i : ℕ) : b / (s + 1) ≤ cut s b (i + 1) - cut s b i := by
  unfold cut
  rw [Nat.succ_mul]
  have := @Nat.div_add_div_le_add_div (i * b) b (s + 1)
  omega

/-- If the short translation covers m digits and the total capacity
suffices, the translation covers each of the intervals. -/
theorem upper {m : ℕ} (hb : b ≤ (s + 1) * m) (i : ℕ) :
    cut s b (i + 1) - cut s b i ≤ m := by
  unfold cut
  rw [Nat.succ_mul]
  have h := Nat.div_le_div_right (c := s + 1) (Nat.add_le_add_left hb (i * b))
  rw [Nat.add_mul_div_left _ _ (show 0 < s + 1 from Nat.succ_pos s)] at h
  omega

/-- Each width is one of the two nearest integers to the mean. -/
theorem balanced (s b i : ℕ) :
    cut s b (i + 1) - cut s b i = b / (s + 1) ∨
      cut s b (i + 1) - cut s b i = b / (s + 1) + 1 := by
  have := upper (Nat.lt_mul_div_succ b (show 0 < s + 1 from Nat.succ_pos s)).le i
  have := lower s b i
  omega

/-- Once the total length is at least the number of intervals all
intervals have positive width. -/
theorem pos (hb : s + 1 ≤ b) (i : ℕ) : cut s b i < cut s b (i + 1) := by
  have : 1 ≤ b / (s + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos s)).mpr (by simpa using hb)
  exact Nat.sub_pos_iff_lt.mp (this.trans (lower s b i))

end Even

end SectionConjecture.LogBound.DigitBlocks
