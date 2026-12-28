import SectionConjecture.LogBound.CostedLists.Envelope
import SectionConjecture.LogBound.PriceBounds.Windows

/-!
# Uniform stage threshold for the ordinary packet payments

Trchoice 34–107 and trcal 473–475. Reserve the normalized charges
before the common growth is chosen. Test the mesh at the two original
orders. A single threshold works for all later packets and positions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CostedLists.Envelope

open Filter

/-- Use the same growth for the lower pitch bound, slope, regular fee,
mesh and terminal charge. Only the ceiling and envelope precede the
threshold. The two orders need not coincide. -/
theorem pitch_reserve (e : Envelope) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ k : ℝ in atTop, ∀ (g c H M Cr : ℝ) (extra : ℕ),
      1 ≤ g → 5 * g ≤ e.C * (1 + Real.log k) ^ e.degree →
      0 < c → 1 / c ≤ g → 1 ≤ H → 0 ≤ M → 16 + 4 * M ≤ g →
      1 ≤ Cr → (extra : ℝ) * Cr ≤ g →
      1 ≤ g * c ∧ (extra : ℝ) ≤ g ∧
      (∀ v : ℝ, (v + 1) / H ≤ g → v + 1 ≤ g * H) ∧
      120 * C * (1 + (extra : ℝ)) ≤ k ^ 8 ∧
      ∃ g₀ : ℝ, 0 ≤ g₀ ∧ g₀ + 4 ≤ g ∧
        ∀ a b : ℕ+, Real.log (a : ℕ) ≤ M * H → Real.log (b : ℕ) ≤ M * H →
          2 * (1 + Real.log (a : ℕ)) + 2 * (1 + Real.log (b : ℕ)) +
            Real.log 2 + 7 ≤ g₀ * H := by
  filter_upwards [PriceBounds.polylog (C := e.C) (u := 1) e.degree e.nonneg one_pos,
    eventually_ge_atTop (240 * C)] with k hk hkC
  intro g c H M Cr extra hg hgk hc hcg hH hM hMg hCr hex
  have hk1 : 1 ≤ k := by linarith
  -- the growth is at most the square root of the scale
  have hsq : (5 * g) ^ 2 ≤ k := by
    simpa only [Real.rpow_one] using hk (5 * g) (by linarith) hgk
  have hgk' : g ≤ k := by nlinarith
  have hext : (extra : ℝ) ≤ g := by
    have h0 : (0 : ℝ) ≤ extra := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hCr h0]
  refine ⟨?_, hext, fun v hv => ?_, ?_, 12 + 4 * M, by linarith, by linarith, ?_⟩
  · rwa [div_le_iff₀ hc] at hcg
  · rwa [div_le_iff₀ (by linarith)] at hv
  · have h1 : 120 * C * (1 + (extra : ℝ)) ≤ 240 * C * g := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1 + (extra : ℝ) ≤ 2 * g by linarith)
        (by linarith : (0 : ℝ) ≤ 120 * C)]
    have h2 : 240 * C * g ≤ k * k := mul_le_mul hkC hgk' (by linarith) (by linarith)
    have h3 : k * k ≤ k ^ 8 := by
      rw [← sq]
      exact pow_le_pow_right₀ hk1 (by norm_num)
    linarith
  · intro a b ha hb
    have hl2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith

end SectionConjecture.LogBound.CostedLists.Envelope
