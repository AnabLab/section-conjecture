import SectionConjecture.LogBound.TransportBounds.Bounds

/-!
# Weights of both factors in relative coordinates

Section 23. Avoid multiplying the degree cost by the number
of active monomials or their exponents.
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

variable (hr : v (a.r i ^ N) ≤ B) (hi : v ((a.r i ^ N)⁻¹) ≤ B)
include hv ha hN hi

include hr hB in
/-- Translation contributes at most one further power of the
endpoint size for each Fourier weight in either direction. -/
theorem line (j : ZMod N) {e : ℤ}
    (he : e = (j.val : ℤ) ∨ e = -(j.val : ℤ)) (k : ℕ) :
    v (coeff k (((a.expand ζ).v i) ^ e).val) ≤ B ^ (k + 1) := by
  rw [v_zpow ha.good, coeff_C_mul, map_mul, pow_succ']
  refine mul_le_mul (signed hB hr hi j.val_lt.le he) ?_ (v.nonneg _) (zero_le_one.trans hB)
  apply unscale hv (pow_ne_zero _ (ha.good.r_ne i)) hi
  rw [relative ha]
  exact binomial hv hN e

/-- All the sheets together still contribute only one
inverse power of the centre per degree. -/
theorem letters (hζ : IsPrimitiveRoot ζ N)
    (j : s.Sheet c i (ZMod N) → ℤ) (k : ℕ) :
    v (coeff k (∏ e, (((a.expand ζ).w e) ^ j e).val)) ≤ B ^ k := by
  apply unscale hv (pow_ne_zero _ (ha.good.r_ne i)) hi
  rw [map_prod]
  refine (integral hv).prod_mem fun e _ => ?_
  have h := sheets hv hN ha hζ e (j e)
  rw [← map_zpow] at h
  exact h

end
end SectionConjecture.LogBound.TransportBounds
