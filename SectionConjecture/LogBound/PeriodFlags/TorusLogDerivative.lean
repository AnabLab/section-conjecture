import SectionConjecture.Foundations.MvPowerSeriesJacobian
import SectionConjecture.LogBound.PeriodFlags.RelativeRowTaylor

/-!
# The logarithmic derivative of the actual torus coordinate

Substitute the displacement divided by the centre into the univariate
logarithm identity. The constant fixes the branch and drops out of the derivative.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open MvPowerSeries

variable {h : ℕ}

private theorem pderiv_log_subst (x : MvPowerSeries (Fin h) ℂ)
    (hx : constantCoeff x = 0) (j : Fin h) :
    pderiv j (PowerSeries.subst x (PowerSeries.log ℂ)) * (1 + x) = pderiv j x := by
  have hs : PowerSeries.HasSubst x := .of_constantCoeff_zero hx
  have inv := congrArg (PowerSeries.substAlgHom (R := ℂ) hs)
    (PowerSeries.derivative_log_mul_one_add_X (A := ℂ))
  rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at inv
  rw [PowerSeries.subst_def, pderiv_subst_eq_sum hs.const, Fintype.sum_unique]
  change PowerSeries.subst x (PowerSeries.derivative (PowerSeries.log ℂ)) * pderiv j x *
    (1 + x) = pderiv j x
  rw [mul_right_comm, inv, one_mul]

/-- The chosen central logarithm before dividing by the Tate period. -/
theorem constantCoeff_rawTorusLog (τ y : ℂˣ) (L : ℂ) (l : Fin h) :
    constantCoeff (rawTorusLog τ y L l) = τ.val * L := by
  have hx : constantCoeff (y⁻¹.val • (X l : MvPowerSeries (Fin h) ℂ)) = 0 := by simp
  rw [rawTorusLog, map_add, PowerSeries.constantCoeff_subst_eq_zero hx _ PowerSeries.constantCoeff_log,
    zero_add, constantCoeff_smul, ← c_eq_algebraMap, constantCoeff_C, smul_eq_mul]

/-- The ordinary logarithm has differential dy/y, including the off-diagonal zeros. -/
theorem jetPartial_rawTorusLog (τ y : ℂˣ) (L : ℂ) (j l : Fin h) :
    jetPartial j (rawTorusLog τ y L l) * (C y.val + X l) = if j = l then 1 else 0 := by
  have den : C y.val + X l =
      y.val • (1 + y⁻¹.val • (X l : MvPowerSeries (Fin h) ℂ)) := by
    rw [smul_add, smul_smul, Units.mul_inv, one_smul, smul_eq_C_mul, mul_one]
  have hx : constantCoeff (y⁻¹.val • (X l : MvPowerSeries (Fin h) ℂ)) = 0 := by simp
  change pderiv j (rawTorusLog τ y L l) * (C y.val + X l) = _
  rw [rawTorusLog, map_add, Derivation.map_smul, Derivation.map_algebraMap, smul_zero, add_zero,
    den, mul_smul_comm, pderiv_log_subst _ hx, Derivation.map_smul, smul_smul,
    Units.mul_inv, one_smul]
  by_cases e : j = l
  · rw [e, pderiv_X_self, ite_eq_left rfl]
  · rw [pderiv_X_of_ne (Ne.symm e), ite_eq_right e]

end SectionConjecture.LogBound.PeriodFlags
