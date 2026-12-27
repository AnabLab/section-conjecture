import SectionConjecture.LogBound.GeneratingLine.RegularLine
import SectionConjecture.LogBound.GeneratingLine.TwoAxes

/-!
# Returning the two auxiliary directions to the original tuple

The vertical coordinates are products of the first direction and a unit
at zero. Record both directions away from zero in the denominator, so the
ordered punctures still describe the exact domain of the original tuple.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes

open Polynomial

variable {I F : Type} [Field F] {c v : I → F}

private def axis {a t : Bool ⊕ I → F} (P : Formula a t) (j : Bool) : F[X] :=
  P.D + X * P.A (.inl j)

private def extra {a t : Bool ⊕ I → F} (P : Formula a t) : F[X] :=
  axis P false * axis P true

variable (z : I → Bool) (hv : ∀ i, z i = true → v i = 1)
  (P : Formula (center c) (jet z v))

/-- Multiply each original vertical unit by the first auxiliary direction.
The quotient of each auxiliary numerator by X is a unit at the cusp. -/
def lower : Formula c v where
  D := P.D ^ 2 * extra P
  B := P.B * P.D * extra P
  A i := (if z i then
      P.A left * P.D + X * axis P false * (P.A (.inr i) + P.B)
    else P.A (.inr i) * P.D) * extra P
  at_zero := by simp [extra, axis, P.at_zero]
  at_one := by simp [extra, axis, P.aux, center, jet, P.at_one]
  cancel := by
    simp only [eval_mul, eval_pow, P.cancel]
    ring
  aux i := by
    by_cases h : z i = true
    · simp [h, hv i h, left, axis, P.aux, P.cancel, center, jet]
      ring
    · simp [h, P.aux, center, jet]
      ring

variable [Algebra F ℂ]

private theorem axis_ne (b : I → ℂ) {w : ℂ} (hw : w ≠ 0) (hd : aeval w P.D ≠ 0)
    (j : Bool) :
    aeval w (axis P j) ≠ 0 ↔ P.atPoint (up z b) w (.inl j) ≠ 0 := by
  have e : P.atPoint (up z b) w (.inl j) = w * aeval w (axis P j) / aeval w P.D := by
    simp only [Formula.atPoint, up, jet, Sum.elim_inl, _root_.map_one,
      mul_one, zero_add, mul_zero, add_zero, axis, _root_.map_add, _root_.map_mul, aeval_X]
    rw [eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
    ring
  rw [e, div_ne_zero_iff, mul_ne_zero_iff, and_iff_right hw, and_iff_left hd]

/-- Off the cusp the new denominator tests the old denominator and
the two additional nonvanishing coordinates at the same point. -/
theorem lower_D (b : I → ℂ) {w : ℂ} (hw : w ≠ 0) :
    aeval w (lower z hv P).D ≠ 0 ↔
      aeval w P.D ≠ 0 ∧ P.atPoint (up z b) w left ≠ 0 ∧ P.atPoint (up z b) w right ≠ 0 := by
  change aeval w (P.D ^ 2 * extra P) ≠ 0 ↔ _
  rw [_root_.map_mul, _root_.map_pow, mul_ne_zero_iff, pow_ne_zero_iff (by decide : 2 ≠ 0)]
  refine and_congr_right fun hd => ?_
  rw [extra, _root_.map_mul, mul_ne_zero_iff, axis_ne z P b hw hd, axis_ne z P b hw hd]

private theorem combine (x y : ℂ) {d : ℂ} (hd : d ≠ 0) :
    x + y / d = (x * d + y) / d := by
  rw [add_div, mul_div_cancel_right₀ _ hd]

private theorem vertical (w a u h : ℂ) {d : ℂ} (hd : d ≠ 0) (hh : d ^ 2 * h ≠ 0) :
    w + w ^ 2 * ((a * d + w * (d + w * a) * u) * h) / (d ^ 2 * h) =
      (w + w ^ 2 * a / d) * (1 + w ^ 2 * u / d) := by
  rw [combine _ _ hh, combine _ _ hd, combine _ _ hd, div_mul_div_comm,
    div_eq_div_iff hh (mul_ne_zero hd hd)]
  ring

/-- The original tuple is read on the same line at every horizontal input
on the prescribed faces. This also holds at the cusp. -/
theorem lower_atPoint (b : I → ℂ) (hb : ∀ i, z i = true → b i = 0)
    {w : ℂ} (hd : aeval w P.D ≠ 0) (hl : aeval w (lower z hv P).D ≠ 0) :
    (lower z hv P).atPoint b w = collapse z (P.atPoint (up z b) w) := by
  have hh : aeval w P.D ^ 2 * aeval w (extra P) ≠ 0 := by
    simpa only [lower, _root_.map_mul, _root_.map_pow] using hl
  funext i
  by_cases h : z i = true
  · simp only [Formula.atPoint, lower, collapse, left, up, jet, Sum.elim_inl,
      Sum.elim_inr, ite_eq_left h, hb i h, hv i h, axis, _root_.map_mul, _root_.map_add,
      _root_.map_pow, _root_.map_zero, _root_.map_one, aeval_X,
      zero_add, mul_one, mul_zero, add_zero]
    exact vertical _ _ _ _ hd hh
  · have hj : jet z v (.inr i) = v i := by simp [jet, h]
    simp only [Formula.atPoint, lower, collapse, up, hj, Sum.elim_inr, ite_eq_right h,
      _root_.map_mul, _root_.map_pow]
    rw [add_right_inj, div_eq_div_iff hh hd]
    ring

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes
