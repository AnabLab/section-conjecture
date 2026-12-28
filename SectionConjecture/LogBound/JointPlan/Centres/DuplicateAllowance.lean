import SectionConjecture.LogBound.JointPlan.Centres.MatchedFrames
import Mathlib.Data.Nat.Log

/-!
# Power bound for the matched basis

The entry sum of the integral projection and the moving dimension are
fixed before choosing the scalar registers. The actual list contributes
one power bound, and the two appearances of the moving basis in the
projection account for the quadratic part of the price.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires

variable {W : FI} {h d R : ℕ} {band : CentralBand} (a : WireSide W h d R band)
    {k p : ℕ}

/-- A fixed real bound, absorbed uniformly for all arithmetic sizes at least two. -/
def fixedPower (T : ℝ) : ℕ := Nat.clog 2 ⌈T⌉₊

theorem le_fixedPower (T : ℝ) (hk : 2 ≤ k) : T ≤ (k : ℝ) ^ fixedPower T := by
  have h : ⌈T⌉₊ ≤ k ^ fixedPower T :=
    (Nat.le_pow_clog (b := 2) (by decide) ⌈T⌉₊).trans (Nat.pow_le_pow_left hk _)
  refine (Nat.le_ceil T).trans ?_
  exact_mod_cast h

/-- This factor depends only on the fixed integral splitting. -/
def duplicateFactor : ℝ :=
  entrySum (a.basis.project.map (Int.cast : ℤ → ℂ)) * (Fintype.card W.α : ℝ) ^ 5

theorem duplicatePrice_eq (B : ℝ) : duplicatePrice a B = max 1 (a.duplicateFactor * B ^ 2) := by
  unfold duplicatePrice duplicateFactor
  apply congrArg (max 1)
  ring

/-- The larger exponent for the two input frames. The integer l pays
for the logarithms of the output, and p pays for the list size. -/
def matchedInputPower (R p l : ℕ) (T : ℝ) : ℕ :=
  max (fixedPower T) ((p + 1 + (l + 1)) * (2 * R - 1))

/-- One multiplication by the list size, one fixed projection factor
and three frame factors. -/
def matchedPower (p l : ℕ) (T : ℝ) : ℕ :=
  p + fixedPower a.duplicateFactor + 3 * matchedInputPower R p l T

theorem le_matchedInputPower (R p l : ℕ) (T : ℝ) (hk : 2 ≤ k) :
    T ≤ (k : ℝ) ^ matchedInputPower R p l T := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact (le_fixedPower T hk).trans (pow_le_pow_right₀ hk₁ (le_max_left _ _))

/-- The same exponent pays for the moving bound on the arc. -/
theorem le_matchedPower (p l : ℕ) (T : ℝ) (hk : 2 ≤ k) :
    T ≤ (k : ℝ) ^ a.matchedPower p l T := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  refine (le_matchedInputPower R p l T hk).trans (pow_le_pow_right₀ hk₁ ?_)
  unfold matchedPower
  omega

/-- The product appearing in both of the matched-frame inequalities. -/
theorem duplicatePrice_power {N : ℕ} (l : ℕ) (T : ℝ) (hk : 2 ≤ k) (hN : N ≤ k ^ p) :
    (N : ℝ) * (duplicatePrice a ((k : ℝ) ^ matchedInputPower R p l T) *
      (k : ℝ) ^ matchedInputPower R p l T) ≤ (k : ℝ) ^ a.matchedPower p l T := by
  let n := matchedInputPower R p l T
  let f := fixedPower a.duplicateFactor
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hsize : (N : ℝ) ≤ (k : ℝ) ^ p := by exact_mod_cast hN
  have hc : duplicatePrice a ((k : ℝ) ^ n) ≤ (k : ℝ) ^ (f + n * 2) := by
    rw [a.duplicatePrice_eq]
    refine max_le (one_le_pow₀ hk₁) ?_
    rw [pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right (le_fixedPower a.duplicateFactor hk) (sq_nonneg _)
  have h0 : 0 ≤ duplicatePrice a ((k : ℝ) ^ n) := zero_le_one.trans (le_max_left _ _)
  calc
    _ ≤ (k : ℝ) ^ p * ((k : ℝ) ^ (f + n * 2) * (k : ℝ) ^ n) :=
      mul_le_mul hsize (mul_le_mul_of_nonneg_right hc (by positivity))
        (mul_nonneg h0 (by positivity)) (by positivity)
    _ = (k : ℝ) ^ a.matchedPower p l T := by
      rw [← pow_add, ← pow_add]
      congr 1
      change p + (f + n * 2 + n) = p + f + 3 * n
      omega

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
