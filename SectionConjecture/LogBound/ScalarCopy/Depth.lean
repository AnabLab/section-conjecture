import SectionConjecture.LogBound.ScalarCopy.Ready
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitIndices

/-!
# From the fixed scalar bands to both register orders

Sections 14 and 16, (14.6) (`eq:size`) and the opening of
Theorem 19.1 (`thm:pair5`). The bands on the ordinary lists
are fixed before the depths of the tests. Their positions may move,
including under the common shift on both copies. Use the arithmetic
scale for the cuts and the square-root label for the order bound.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence.Groups

variable {r : ℕ → Region} {k w : ℕ → ℕ} {l : Filter ℕ} {b : ℝ}

/-- An upper bound on the binary widths in units of log k. -/
def Fits (r : ℕ → Region) (k : ℕ → ℕ) (l : Filter ℕ) (b : ℝ) : Prop :=
  ∀ c : ℝ, b < c → ∀ᶠ j in l,
    (r j).len * Real.log 2 ≤ c * Real.log (k j)

namespace Fits

/-- The simultaneous relabelling of the two endpoints has no cost. -/
theorem shift (h : Fits r k l b) (a : ℕ → ℤ) :
    Fits (fun j => (r j).shift (a j)) k l b := by
  simpa only [Fits, Region.len_shift] using h

/-- A band whose macroscopic endpoints converge, in the notation of
the full-band calculus of [S]. -/
theorem of_box {S : OAI.Analysis.Scale ℕ} {x y : ℝ} (h : S.Box r x y)
    (hb : y - x ≤ b) (hk : ∀ᶠ j in S.U, 1 < k j)
    (hw : ∀ᶠ j in S.U, S.weight j = (Real.log (k j))⁻¹) :
    Fits r k S.U b := by
  intro c hc
  filter_upwards [h.tendsto_len.eventually_lt_const (hb.trans_lt hc), hk, hw] with j hj hv hw'
  have hlog : 0 < Real.log (k j) := Real.log_pos (by exact_mod_cast hv)
  rw [hw', inv_mul_lt_iff₀ hlog, mul_comm (Real.log _)] at hj
  exact hj.le

/-- Rounding both ends down at any marker loses at most one digit.
The unrounded positions are in natural logarithmic units. -/
theorem rounded {J : Region} {x y : ℝ}
    (lo : J.lo = Digit.index x) (hi : J.hi = Digit.index y) :
    J.len * Real.log 2 ≤ y - x + Real.log 2 := by
  have h : (J.len : ℝ) = J.hi - J.lo := by exact_mod_cast J.len_int
  rw [h, lo, hi, sub_mul]
  have hu : (Digit.index y : ℝ) * Real.log 2 ≤ y := Digit.index_lower _
  have hl : x < (Digit.index x : ℝ) * Real.log 2 + Real.log 2 := Digit.index_upper _
  linarith

/-- Arbitrary positions of both cuts, with bounded extra padding.
The padding can be chosen after the comparison parameters. -/
theorem of_cuts (hk : Tendsto k l atTop) (B : ℝ)
    (cuts : ∀ᶠ j in l, ∃ x y : ℝ, (r j).lo = Digit.index x ∧
      (r j).hi = Digit.index y ∧ y - x ≤ b * Real.log (k j) + B) :
    Fits r k l b := by
  intro c hc
  have hg : Tendsto (fun j => Real.log (k j)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  filter_upwards [cuts, hg.eventually (eventually_ge_atTop ((B + Real.log 2) / (c - b)))]
    with j hj hl
  obtain ⟨x, y, lo, hi, hd⟩ := hj
  have h := (div_le_iff₀ (sub_pos.mpr hc)).mp hl
  linarith [rounded lo hi]

/-- Exponent for a single real column. The factor two is from
`k = w²`, independent of the real and imaginary copies. -/
def power (b : ℝ) : ℕ := ⌈2 * b⌉₊ + 1

/-- One integer exponent chosen solely from the band width. -/
theorem order (h : Fits r k l b) (sq : ∀ᶠ j in l, k j = w j ^ 2)
    (hw : ∀ᶠ j in l, 0 < w j) :
    ∀ᶠ j in l, 2 ^ (r j).len ≤ w j ^ power b := by
  have hc : b < (power b : ℝ) / 2 := by
    simp only [power, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (2 * b)]
  filter_upwards [h _ hc, sq, hw] with j hj he hp
  have hv : 0 < (w j : ℝ) := by exact_mod_cast hp
  have ht : (2 : ℝ) ^ (r j).len ≤ (w j : ℝ) ^ power b := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    rw [he, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hj
    linarith
  exact_mod_cast ht

end Fits

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J : FI}

/-- The single-column part of the order constraint in the measured diagram. -/
theorem Labels.depth_of_fits {p : Labels f I J} (h : Fits p.region k l b)
    (sq : ∀ᶠ j in l, k j = w j ^ 2) (hw : ∀ᶠ j in l, 0 < w j) :
    p.Depth w l (Fits.power b) :=
  h.order sq hw

end
end SectionConjecture.LogBound.ScalarCopy
