import SectionConjecture.LogBound.CurveAnchor.Comparison
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreResidues

/-!
# Trace projection of the Legendre Hom

In the order loop, path, the two rows are trace against the residue
and ordinary trace. The same formulas apply over ℚ in the Betti
marking and over ℂ in the de Rham frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

local notation "τ" => (2 * Real.pi * Complex.I : ℂ)

/-- The same coordinate order as the Kummer trace quotient. -/
def rows {R : Type} [CommRing R] (N : Square R) : Square R →ₗ[R] (Fin 2 → R) where
  toFun Z := ![trace (N * Z), trace Z]
  map_add' X Y := by
    ext i
    fin_cases i <;> simp [Matrix.mul_add]
  map_smul' a X := by
    ext i
    fin_cases i <;> simp

/-- The trace rows kill the image of the commutator. -/
lemma balances (N Z : Sq) : rows N (N * Z) = rows N (Z * N) := by
  change ![trace (N * (N * Z)), trace (N * Z)] =
    ![trace (N * (Z * N)), trace (Z * N)]
  rw [← Matrix.mul_assoc N Z N, trace_mul_comm (N * Z) N, trace_mul_comm N Z]

private lemma conjugate (C : GL Ix ℂ) (X : Sq) :
    trace (C.val * X * C.val⁻¹) = trace X := by
  rw [trace_mul_cycle, ← Matrix.coe_units_inv, Units.inv_mul, Matrix.one_mul]

/-- The lower left entry is the difference of the chosen logarithms. -/
theorem period_rows (N : Sq) (C : GL Ix ℂ)
    (h : N = C.val * (τ • -num 0) * C⁻¹.val) (hn : N * N = 0) (x : ℂ) (X : Sq) :
    let Z := C.val * X * C.val⁻¹
    rows N Z + (x / τ) • rows N (N * Z) =
      !![τ, 0; x, 1] *ᵥ rows (-num 0) X := by
  let Z := C.val * X * C.val⁻¹
  have ht : trace (N * Z) = τ * trace (-num 0 * X) := by
    unfold Z
    rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ C⁻¹.val,
        Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc C.val, conjugate,
        Matrix.smul_mul, trace_smul, smul_eq_mul]
  have z : trace (N * (N * Z)) = 0 := by rw [← Matrix.mul_assoc, hn, Matrix.zero_mul, trace_zero]
  have ne : τ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  change ![trace (N * Z), trace Z] + (x / τ) • ![trace (N * (N * Z)), trace (N * Z)] =
    !![τ, 0; x, 1] *ᵥ ![trace (-num 0 * X), trace X]
  rw [ht, z, show trace Z = trace X from conjugate C X]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← mul_assoc, add_comm]
  left
  rw [mul_assoc, mul_assoc, ← mul_assoc (2:ℂ), div_mul_cancel₀ _ ne]

end SectionConjecture.LogBound.CurveAnchor.Legendre
