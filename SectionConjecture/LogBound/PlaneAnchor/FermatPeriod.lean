import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Nonzero Fermat periods on the four oriented arcs

On the Fermat curve `x ^ d + y ^ d = 1`, the four arcs `x = a * s ^ (1 / d)`,
`y = b * (1 - s) ^ (1 / d)` for `0 ≤ s ≤ 1` and `a, b ∈ {1, ζ}` form, with alternating signs, an
oriented cycle. This file computes the integral of `x ^ (i - 1) * dx / y ^ (d - j)` along each arc:
it is `a ^ i * b ^ j / d` times the Beta value `B(i / d, j / d)` (`limb_period`). The alternating
sum of the four integrals is therefore `(1 - ζ ^ i) * (1 - ζ ^ j) / d * B(i / d, j / d)`, which does
not vanish if `ζ` is a primitive `d`-th root of unity (`period_ne_zero`).

This is the scalar integration in C2 step 6 of the plan on issue #2721 (issue #3024). The
identification of the cycle with the four arcs is not part of this file.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat
open MeasureTheory

/-- The branch of x^d = s with multiplier a, on the unit interval. -/
def limb (d : ℕ) (a : ℂ) (s : ℝ) : ℂ :=
  a * (↑(s ^ (1 / (d : ℝ))) : ℂ)

/-- Pullback of the holomorphic form x^(i-1) dx / y^(d-j) along one arc. -/
def form (d i j : ℕ) (a b : ℂ) (s : ℝ) : ℂ :=
  limb d a s ^ (i - 1) * deriv (limb d a) s / limb d b (1 - s) ^ (d - j)

/-- Alternating sum of the four lifts with the two adjacent choices
for each of the two coordinates. -/
def period (d i j : ℕ) (ζ : ℂ) : ℂ :=
  ∫ s : ℝ in (0 : ℝ)..1,
    form d i j 1 1 s - form d i j ζ 1 s - form d i j 1 ζ s + form d i j ζ ζ s

namespace FermatPeriod

/-- The derivative of a branch of `x ^ d = s` at a positive real number. -/
lemma deriv_limb (d : ℕ) (a : ℂ) {s : ℝ} (hs : 0 < s) :
    deriv (limb d a) s = a * (↑(1 / (d : ℝ) * s ^ (1 / (d : ℝ) - 1)) : ℂ) :=
  ((Real.hasDerivAt_rpow_const (p := 1 / (d : ℝ)) (Or.inl hs.ne')).ofReal_comp.const_mul a).deriv

/-- The powers of `s` and `1 - s` in the pulled back form, combined on the open unit interval. -/
lemma real_density {d i j : ℕ} (hi : 0 < i) (hjd : j < d) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    (s ^ (1 / (d : ℝ))) ^ (i - 1) * (1 / (d : ℝ) * s ^ (1 / (d : ℝ) - 1)) /
        ((1 - s) ^ (1 / (d : ℝ))) ^ (d - j) =
      1 / d * (s ^ ((i : ℝ) / d - 1) * (1 - s) ^ ((j : ℝ) / d - 1)) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1' : 0 < 1 - s := sub_pos.2 h1
  have hx : (s ^ (1 / (d : ℝ))) ^ (i - 1) * s ^ (1 / (d : ℝ) - 1) = s ^ ((i : ℝ) / d - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0, Nat.cast_sub hi]
    congr 1
    push_cast
    ring
  have hy : (((1 - s) ^ (1 / (d : ℝ))) ^ (d - j))⁻¹ = (1 - s) ^ ((j : ℝ) / d - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1'.le, ← Real.rpow_neg h1'.le,
      Nat.cast_sub hjd.le]
    congr 1
    field_simp
    ring
  rw [← hx, ← hy]
  ring

/-- On the open unit interval, the pulled back form is a constant times the Beta integrand. -/
lemma form_eq {d i j : ℕ} (hi : 0 < i) (hjd : j < d) {a b : ℂ} (hb : b ^ d = 1)
    {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    form d i j a b s = a ^ i * b ^ j / d *
      ((s : ℂ) ^ ((i : ℂ) / d - 1) * (1 - (s : ℂ)) ^ ((j : ℂ) / d - 1)) := by
  have hd : d ≠ 0 := by omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp [hd] at hb
  have hbj : (b ^ (d - j))⁻¹ = b ^ j :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_add, Nat.add_sub_cancel' hjd.le, hb])
  have ha : a ^ (i - 1) * a = a ^ i := by rw [← pow_succ, Nat.sub_add_cancel hi]
  have hreal := congrArg (fun r : ℝ ↦ (r : ℂ)) (real_density hi hjd h0 h1)
  have hsc : (s : ℂ) ^ ((i : ℂ) / d - 1) = ((s ^ ((i : ℝ) / d - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow h0.le]
    push_cast
    rfl
  have htc : (1 - (s : ℂ)) ^ ((j : ℂ) / d - 1) = (((1 - s) ^ ((j : ℝ) / d - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (sub_pos.2 h1).le]
    push_cast
    rfl
  rw [form, deriv_limb d a h0, limb, limb, hsc, htc]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_mul (1 / (d : ℝ)) (_ * _), Complex.ofReal_mul (s ^ _)] at hreal
  calc _ = (a ^ (i - 1) * a) * (b ^ (d - j))⁻¹ *
        (((s ^ (1 / (d : ℝ)) : ℝ) : ℂ) ^ (i - 1) *
          ((1 / (d : ℝ) * s ^ (1 / (d : ℝ) - 1) : ℝ) : ℂ) /
          (((1 - s) ^ (1 / (d : ℝ)) : ℝ) : ℂ) ^ (d - j)) := by
        rw [mul_pow, mul_pow, div_eq_mul_inv, mul_inv]
        ring
    _ = _ := by
        rw [hreal, ha, hbj]
        push_cast
        ring

/-- The quotient of two positive natural numbers has positive real part. -/
lemma re_div_pos {d i : ℕ} (hi : 0 < i) (hd : 0 < d) : 0 < ((i : ℂ) / d).re := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  positivity

/-- The Beta function has no zero with both arguments in the right half plane. -/
lemma betaIntegral_ne_zero {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.betaIntegral u v ≠ 0 := by
  intro h
  have := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
  rw [h, mul_zero] at this
  exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hu) (Complex.Gamma_ne_zero_of_re_pos hv) this

end FermatPeriod

open FermatPeriod

set_option linter.unusedVariables false in
/-- The pulled back form is integrable along each arc, and its integral is `a ^ i * b ^ j / d`
times the Beta value `B(i / d, j / d)`. On the open interval the integrand is a constant times the
Beta integrand; the endpoints are a null set. The hypothesis
`ha` says that the arc lies on the curve; the computation does not use it. -/
theorem limb_period {d i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hlt : i + j < d)
    {a b : ℂ} (ha : a ^ d = 1) (hb : b ^ d = 1) :
    IntervalIntegrable (form d i j a b) volume 0 1 ∧
    (∫ s : ℝ in (0 : ℝ)..1, form d i j a b s) =
      a ^ i * b ^ j / d * Complex.betaIntegral ((i : ℂ) / d) ((j : ℂ) / d) := by
  have hae : ∀ᵐ s : ℝ, s ∈ Set.uIoc (0 : ℝ) 1 → a ^ i * b ^ j / d *
      ((s : ℂ) ^ ((i : ℂ) / d - 1) * (1 - (s : ℂ)) ^ ((j : ℂ) / d - 1)) = form d i j a b s := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs1 hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact (form_eq hi (by omega) hb hs.1 (lt_of_le_of_ne hs.2 hs1)).symm
  constructor
  · exact ((Complex.betaIntegral_convergent (re_div_pos hi (by omega))
      (re_div_pos hj (by omega))).const_mul _).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).2 hae)
  · rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      Complex.betaIntegral]

/-- The alternating sum of the four periods is `(1 - ζ ^ i) * (1 - ζ ^ j) / d` times the Beta value
`B(i / d, j / d)`, and none of these factors vanishes. -/
theorem period_ne_zero {d i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hlt : i + j < d)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ d) :
    period d i j ζ ≠ 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨i11, e11⟩ := limb_period hi hj hlt (one_pow d) (one_pow d)
  obtain ⟨iz1, ez1⟩ := limb_period hi hj hlt hz.pow_eq_one (one_pow d)
  obtain ⟨i1z, e1z⟩ := limb_period hi hj hlt (one_pow d) hz.pow_eq_one
  obtain ⟨izz, ezz⟩ := limb_period hi hj hlt hz.pow_eq_one hz.pow_eq_one
  have key : period d i j ζ = (1 - ζ ^ i) * (1 - ζ ^ j) / d *
      Complex.betaIntegral ((i : ℂ) / d) ((j : ℂ) / d) := by
    rw [period, intervalIntegral.integral_add ((i11.sub iz1).sub i1z) izz,
      intervalIntegral.integral_sub (i11.sub iz1) i1z, intervalIntegral.integral_sub i11 iz1,
      e11, ez1, e1z, ezz]
    ring
  rw [key]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero
    (sub_ne_zero.2 (hz.pow_ne_one_of_pos_of_lt hi.ne' (by omega)).symm)
    (sub_ne_zero.2 (hz.pow_ne_one_of_pos_of_lt hj.ne' (by omega)).symm)) hd)
    (betaIntegral_ne_zero (re_div_pos hi (by omega)) (re_div_pos hj (by omega)))

end SectionConjecture.LogBound.PlaneAnchor.Fermat
