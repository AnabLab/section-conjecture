import SectionConjecture.LogBound.PriceBounds.Orders
import SectionConjecture.LogBound.ReceiverSize.Depth

/-!
# Uniform receiver allowance for the ramp

Trchoice 96–116 and trwindow 314–358. The weight determining the
receiver temperature is the same one used in rounding both depths.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverSize

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Arith PriceBounds

/-- A common bound on the two depths suffices. No bound on the other
coordinates is needed. Keep the same positive weight throughout. -/
theorem rounded_ramp {L : Type} {S W : L → ℝ} {x y : L} {b j : ℕ}
    {k d D G C A : ℝ} (hk : 2 ≤ k) (hA : 0 < A) (hC : 0 ≤ C)
    (h : Orders k b j d D G) (hg : G ≤ k ^ 8) (hW : Rounded S A k W)
    (hx : 0 ≤ S x) (hy : 0 ≤ S y)
    (h₀ : S x ≤ C * k) (h₁ : S y ≤ C * k) :
    A * tick b * D * max |W x| |W y| ≤ signal k j * (2 * C) := by
  have pk : 0 < k := by linarith
  have hs := PeriodBounds.signal_pos (by linarith : (1 : ℝ) < k) j
  have hr : ∀ {i : L}, 0 ≤ S i → S i ≤ C * k → |W i| ≤ 2 * (C * k / A) := by
    intro i hS hi
    have h0 := div_nonneg hS hA.le
    have h₂ : 1 / (2 * k) ≤ 1 :=
      (div_le_iff₀ (by linarith : 0 < 2 * k)).mpr (by linarith)
    have h₃ := (hW i).trans (mul_le_of_le_one_left h0 h₂)
    have h₄ : S i / A ≤ C * k / A := div_le_div_of_nonneg_right hi hA.le
    rw [abs_le] at h₃ ⊢
    constructor <;> linarith
  have hm : max |W x| |W y| ≤ 2 * (C * k / A) := max_le (hr hx h₀) (hr hy h₁)
  have ht : tick b * D ≤ signal k j / k := by
    calc
      _ ≤ G * signal k j / k ^ 9 := h.taylor
      _ ≤ k ^ 8 * signal k j / k ^ 9 := by gcongr
      _ = signal k j / k := by field_simp
  calc
    A * tick b * D * max |W x| |W y| = A * (tick b * D) * max |W x| |W y| := by ring
    _ ≤ A * (signal k j / k) * (2 * (C * k / A)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht hA.le) hm
        (le_max_of_le_left (abs_nonneg _)) (by positivity)
    _ = signal k j * (2 * C) := by field_simp

end SectionConjecture.LogBound.ReceiverSize
