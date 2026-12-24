import SectionConjecture.LogBound.IntegralGerms.Factors
import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.RadicalSeries

/-!
# Integral marked roots in the additive coordinate

Lemma 21.5 (`lem:fixD`). The pinned Fourier frame expands in
w−a, while the argument in §21 uses (w−a)/a. The factor in
`RadicalBounds.rho` is a unit, uniformly in the degree.
-/

namespace SectionConjecture.LogBound.IntegralFrames

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames PolyAction HeightBounds.RadicalBounds
open PowerSeries IntegralGerms

variable {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {i : s.Q}
    {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (hN : v N = 1)
    {ζ : ℂ} {a : EndpointRoots s c i N} (ha : a.Settled v ζ)
    (hu : v (a.r i ^ N) = 1)

include hN hu

/-- Integral coefficients of the signed binomial factor in
the actual local parameter of the pinned frame. -/
theorem integral_rho (j : ℤ) : rho a j ∈ integral hv := by
  intro k
  rw [rho, coeff_rescale, map_mul, map_pow, map_inv₀, hu, inv_one, one_pow, one_mul]
  exact bound hv (binomial hv hN j) k

include ha in
/-- The translation factor admits arbitrary signed powers
without a loss at the receiving place. -/
theorem translation : Controlled hv ((a.expand ζ).v i) := by
  have hi : v (a.r i) = 1 := by
    apply (pow_left_inj₀ (v.nonneg _) zero_le_one (NeZero.ne N)).mp
    rw [← map_pow, hu, one_pow]
  intro j
  rw [v_zpow ha.good]
  exact (integral hv).mul_mem (constant hv (by rw [map_zpow₀, hi, one_zpow]))
    (integral_rho hv hN hu j)

/-- The marked sheets are exactly those used in the actual
endpoint series, at the corrected scale. -/
def sheets (u : ↥(s.active c i)) :
    Sheets v N ζ (monoEval u.val a.r) (rho a (u.val i)) where
  w b := (a.expand ζ).w (u,b)
  power b := by
    rw [ha.good.w_expand_pow, mono_v ha.good, map_mul C, map_neg, neg_mul, neg_mul,
      ← mul_assoc, sub_eq_add_neg]
  marked b := by
    rw [ha.good.w_cc, neg_mul]
    exact ha.branch (u,b)

include ha in
/-- The finite place controls every sheet of every active
monomial, with the branch convention already in the frame. -/
theorem sheet (hζ : IsPrimitiveRoot ζ N) (e : s.Sheet c i (ZMod N)) :
    Controlled hv ((a.expand ζ).w e) := by
  have h := Radicals.abs_primitive hζ v
  have hm := (ha.branch e).small
  rw [rise, v.map_neg, map_mul, map_pow, h, one_pow, one_mul] at hm
  exact IntegralGerms.sheet hv hN h hm (rho_cc a _) (integral_rho hv hN hu _)
    (sheets ha e.1) e.2

end
end SectionConjecture.LogBound.IntegralFrames
