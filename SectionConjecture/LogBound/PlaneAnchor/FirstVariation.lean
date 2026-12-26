import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Basic

/-!
# First variation of a repeated factor in a discriminant

This file proves the transversality input for the Sylvester calculation in C2.2 of the
curve construction on issue #2721, as stated in issue #3106.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Projection

open Polynomial

set_option linter.unusedVariables false in
/-- The transversality input to the Sylvester calculation for F and F'.
The common factor consists of the ordinary double roots. -/
theorem transverse {K : Type} [Field K] [CharZero K] (D H J b : Polynomial K)
    (der : derivative (D * H) = D * J) (simple : IsCoprime D (derivative D))
    (reduced : IsCoprime H J) (hd : D ≠ 0) (hb : IsCoprime D b) :
    IsCoprime D (H * derivative b - J * b) := by
  have hmul : D ∣ derivative D * H := by
    refine ⟨J - derivative H, ?_⟩
    rw [mul_sub]
    rw [derivative_mul] at der
    exact eq_sub_of_add_eq der
  have hDH : D ∣ H := simple.dvd_of_dvd_mul_left hmul
  have hDJ : IsCoprime D J := reduced.of_isCoprime_of_dvd_left hDH
  obtain ⟨Q, hQ⟩ := hDH
  rw [hQ, mul_assoc, IsCoprime.mul_sub_left_right_iff]
  exact hDJ.mul_right hb

end SectionConjecture.LogBound.PlaneAnchor.Projection
