import SectionConjecture.LogBound.TransportBounds.Scale

/-!
# Degree loss at a nonunit centre

Section 23. Separate the bounded constant attached to the
logarithm factor from one radius loss per Taylor degree.
-/

namespace SectionConjecture.LogBound.TransportBounds

noncomputable section
open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames PolyAction HeightBounds.RadicalBounds
open PowerSeries IntegralGerms

variable {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {i : s.Q}
    {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (hN : v N = 1)
    {ζ : ℂ} {a : EndpointRoots s c i N} (ha : a.Settled v ζ)

variable {B : ℝ} (hB : 1 ≤ B)

include hB

/-- A fractional power up to exponent one, with no dependence
on the order of the chosen root. -/
theorem shorter {x : ℂ} {n m : ℕ} (h : v (x ^ n) ≤ B) (he : m ≤ n) :
    v (x ^ m) ≤ B := by
  rw [map_pow] at h ⊢
  rcases le_total (v x) 1 with hx | hx
  · exact (pow_le_one₀ (v.nonneg _) hx).trans hB
  · exact (pow_le_pow_right₀ hx he).trans h

/-- Control the two possible signs in the logarithm factor. -/
theorem signed {x : ℂ} {n m : ℕ} (h : v (x ^ n) ≤ B)
    (h' : v ((x ^ n)⁻¹) ≤ B) (he : m ≤ n) {e : ℤ}
    (hs : e = (m : ℤ) ∨ e = -(m : ℤ)) : v (x ^ e) ≤ B := by
  rcases hs with rfl | rfl
  · rw [zpow_natCast]
    exact shorter hB h he
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact shorter hB (by rwa [inv_pow]) he

omit hB in
/-- Return to additive coefficients. Every Taylor degree
costs one inverse power of the centre. -/
theorem unscale {x : ℂ} (hx : x ≠ 0) (hi : v x⁻¹ ≤ B) {f : ℂ⟦X⟧}
    (h : rescale x f ∈ integral hv) (k : ℕ) : v (coeff k f) ≤ B ^ k := by
  have he : rescale x⁻¹ (rescale x f) = f := by
    rw [rescale_rescale, mul_inv_cancel₀ hx, rescale_one]
    rfl
  conv_lhs => rw [← he]
  rw [coeff_rescale, map_mul, map_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (v.nonneg _) k) (bound hv h k)).trans
    (pow_le_pow_left₀ (v.nonneg _) hi k)

end
end SectionConjecture.LogBound.TransportBounds
