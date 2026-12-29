import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-!
# A cylinder in the split Legendre cubic

This file proves the explicit cylinder construction of C2.16b in the curve construction
for issue #2721, as stated in issue #3222. A signed real-radical formula gives a continuous
square root along each fixed radial leg, including legs meeting the negative real axis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.SplitCubic

open scoped unitInterval

namespace CubicProbe

/-- A continuous square-root formula with a fixed choice of sign for the imaginary part. -/
def signedRoot (e : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) +
    Complex.I * (e : ℂ) * (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ)

/-- The signed radical formula is continuous even at the origin and the real axis. -/
lemma continuous_signedRoot (e : ℝ) : Continuous (signedRoot e) := by
  unfold signedRoot
  fun_prop

/-- On the half-plane selected by the sign, the radical formula squares to its argument. -/
lemma signedRoot_sq (e : ℝ) (he : e ^ 2 = 1) (z : ℂ) (hz : 0 ≤ e * z.im) :
    signedRoot e z ^ 2 = z := by
  let a := Real.sqrt ((‖z‖ + z.re) / 2)
  let b := Real.sqrt ((‖z‖ - z.re) / 2)
  have ha : a ^ 2 = (‖z‖ + z.re) / 2 :=
    Real.sq_sqrt (by linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1])
  have hb : b ^ 2 = (‖z‖ - z.re) / 2 :=
    Real.sq_sqrt (by linarith [Complex.re_le_norm z])
  have hab : (2 * a * b) ^ 2 = z.im ^ 2 := by
    calc
      (2 * a * b) ^ 2 = 4 * (a ^ 2) * (b ^ 2) := by ring
      _ = z.im ^ 2 := by rw [ha, hb]; nlinarith [Complex.sq_norm_sub_sq_re z]
  have hcross : 2 * a * b = e * z.im := by
    apply (sq_eq_sq₀ (by dsimp [a, b]; positivity) hz).mp
    rw [hab, mul_pow, he, one_mul]
  have him : 2 * a * (e * b) = z.im := by
    nlinarith [congrArg (e * ·) hcross]
  have hre : a ^ 2 - (e * b) ^ 2 = z.re := by
    rw [mul_pow, he, one_mul, ha, hb]
    ring
  apply Complex.ext <;> simp only [signedRoot, pow_two, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero,
    zero_add]
  · change a * a - e * b * (e * b) = z.re
    nlinarith [hre]
  · change a * (e * b) + e * b * a = z.im
    nlinarith [him]

/-- On the nonnegative real axis the formula is the ordinary nonnegative square root. -/
lemma signedRoot_ofReal (e a : ℝ) (ha : 0 ≤ a) :
    signedRoot e (a : ℂ) = (Real.sqrt a : ℂ) := by
  simp [signedRoot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

/-- The first coordinate of the cylinder, expressed using real parameters. -/
def abscissa (w : ℂ) (r u : ℝ) : ℂ :=
  1 - (1 - ((r : ℂ) * w) ^ 2) * ((2 * u - 1 : ℝ) : ℂ) ^ 2

/-- The imaginary part of the first coordinate stays in the half-plane of the leg. -/
lemma abscissa_im (w : ℂ) (r u : ℝ) :
    (abscissa w r u).im = (r * (2 * u - 1)) ^ 2 * (w ^ 2).im := by
  simp only [abscissa, mul_pow, ← Complex.ofReal_pow, Complex.sub_im,
    Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero]
  ring

/-- The second coordinate, using the signed radical and the real semicircle factor. -/
def ordinate (e : ℝ) (w : ℂ) (r u : ℝ) : ℂ :=
  Complex.I * (1 - ((r : ℂ) * w) ^ 2) * ((2 * u - 1 : ℝ) : ℂ) *
    (Real.sqrt (1 - (2 * u - 1) ^ 2) : ℂ) * signedRoot e (abscissa w r u)

/-- Both coordinate formulas vary continuously with the two real parameters. -/
lemma continuous_coordinates (e : ℝ) (w : ℂ) :
    Continuous (fun p : ℝ × ℝ ↦ (abscissa w p.1 p.2, ordinate e w p.1 p.2)) := by
  have hx : Continuous (fun p : ℝ × ℝ ↦ abscissa w p.1 p.2) := by
    unfold abscissa
    fun_prop
  apply hx.prodMk
  unfold ordinate
  exact ((((continuous_const.mul (by fun_prop)).mul (by fun_prop)).mul
    (by fun_prop)).mul ((continuous_signedRoot e).comp hx))

/-- Restriction of the explicit coordinate formulas to the parameter square. -/
def cylinder (e : ℝ) (w : ℂ) : C(I × I, ℂ × ℂ) where
  toFun p := (abscissa w (p.1 : ℝ) (p.2 : ℝ), ordinate e w (p.1 : ℝ) (p.2 : ℝ))
  continuous_toFun := by
    have hc : Continuous (fun p : I × I ↦ ((p.1 : ℝ), (p.2 : ℝ))) := by fun_prop
    apply Continuous.comp (continuous_coordinates e w) hc

/-- The two coordinate formulas satisfy the Legendre equation on the real strip. -/
lemma coordinates_equation (e : ℝ) (he : e ^ 2 = 1) (w : ℂ)
    (hw : 0 ≤ e * (w ^ 2).im) (r u : ℝ) (hu : 0 ≤ 1 - (2 * u - 1) ^ 2) :
    ordinate e w r u ^ 2 =
      abscissa w r u * (abscissa w r u - 1) *
        (abscissa w r u - ((r : ℂ) * w) ^ 2) := by
  have hx : 0 ≤ e * (abscissa w r u).im := by
    rw [abscissa_im]
    nlinarith [mul_nonneg (sq_nonneg (r * (2 * u - 1))) hw]
  have hb := signedRoot_sq e he (abscissa w r u) hx
  have hs : (Real.sqrt (1 - (2 * u - 1) ^ 2) : ℂ) ^ 2 =
      ((1 - (2 * u - 1) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hu]
  simp only [ordinate, mul_pow, Complex.I_sq, hs, hb]
  unfold abscissa
  push_cast
  ring

/-- The real semicircle factor is defined on the entire unit interval. -/
lemma semicircle_nonneg (u : I) : 0 ≤ 1 - (2 * (u : ℝ) - 1) ^ 2 := by
  nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2)]

/-- At the zero parameter the coordinates are the prescribed nodal normalization. -/
lemma coordinates_zero (e : ℝ) (w : ℂ) (u : I) :
    (abscissa w 0 u, ordinate e w 0 u) =
      ((Complex.I * (2 * (u : ℂ) - 1)) ^ 2 + 1,
        ((Complex.I * (2 * (u : ℂ) - 1)) ^ 2 + 1) *
          (Complex.I * (2 * (u : ℂ) - 1))) := by
  have hx : abscissa w 0 u = ((1 - (2 * (u : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
    simp [abscissa]
  have hb := signedRoot_ofReal e (1 - (2 * (u : ℝ) - 1) ^ 2) (semicircle_nonneg u)
  have hs : (Real.sqrt (1 - (2 * (u : ℝ) - 1) ^ 2) : ℂ) ^ 2 =
      ((1 - (2 * (u : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (semicircle_nonneg u)]
  apply Prod.ext
  · rw [hx, mul_pow, Complex.I_sq]
    push_cast
    ring
  · simp only [ordinate, Complex.ofReal_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
      sub_zero, mul_one, hx, hb]
    calc
      _ = Complex.I * ((2 * (u : ℝ) - 1 : ℝ) : ℂ) *
          (Real.sqrt (1 - (2 * (u : ℝ) - 1) ^ 2) : ℂ) ^ 2 := by ring
      _ = _ := by rw [hs, mul_pow, Complex.I_sq]; push_cast; ring

end CubicProbe

/-- A cylinder of closed paths over any fixed complex radial leg.
At zero the loop lifts from −i to +i and crosses the pinch once.
The square root used to build this cylinder may depend on the leg. -/
theorem probe (w : ℂ) :
    ∃ F : C(I × I, ℂ × ℂ),
      (∀ r u : I, let t := ((r : ℂ) * w) ^ 2
        let x := (F (r, u)).1
        x = 1 - (1 - t) * (2 * (u : ℂ) - 1) ^ 2 ∧
        (F (r, u)).2 ^ 2 = x * (x - 1) * (x - t)) ∧
      (∀ r : I, F (r, 0) = (((r : ℂ) * w) ^ 2, 0) ∧ F (r, 1) = F (r, 0)) ∧
      ∀ u : I, let z := Complex.I * (2 * (u : ℂ) - 1)
        F (0, u) = (z ^ 2 + 1, (z ^ 2 + 1) * z) := by
  obtain ⟨e, he, hw⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ 0 ≤ e * (w ^ 2).im := by
    by_cases h : 0 ≤ (w ^ 2).im
    · exact ⟨1, by norm_num, by simpa using h⟩
    · exact ⟨-1, by norm_num, by simp; linarith⟩
  let F := CubicProbe.cylinder e w
  refine ⟨F, ?_, ?_, ?_⟩
  · intro r u
    constructor
    · change CubicProbe.abscissa w r u = _
      simp [CubicProbe.abscissa]
    · exact CubicProbe.coordinates_equation e he w hw r u
        (CubicProbe.semicircle_nonneg u)
  · intro r
    constructor
    · apply Prod.ext <;>
        norm_num [F, CubicProbe.cylinder, CubicProbe.abscissa, CubicProbe.ordinate]
    · apply Prod.ext <;>
        norm_num [F, CubicProbe.cylinder, CubicProbe.abscissa, CubicProbe.ordinate]
  · intro u
    exact CubicProbe.coordinates_zero e w u

end SectionConjecture.LogBound.PlaneAnchor.SplitCubic
