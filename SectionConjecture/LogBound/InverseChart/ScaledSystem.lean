import SectionConjecture.LogBound.InverseChart.System

/-!
# Scaling a fixed implicit system

Trperiod 779–795. Multiply the inputs by the square of the
denominator, and divide the unknowns by the denominator.
Each fixed coefficient then carries a clearing factor.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries

variable {k J σ : Type} [Field k]

/-- Substitute the same multiple of each parameter. -/
def scale (J : Type) (a : k) : MvPowerSeries J k →ₐ[k] MvPowerSeries J k :=
  rescaleAlgHom (fun _ => a)

theorem scale_coeff (a : k) (f : MvPowerSeries J k) (d : J →₀ ℕ) :
    coeff d (scale J a f) = a ^ d.degree * coeff d f := by
  rw [scale, rescaleAlgHom_apply, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem scale_X (a : k) (j : J) : scale J a (X j) = a • X j := by
  rw [scale, rescaleAlgHom, substAlgHom_apply, subst_X (HasSubst.smul_X _)]
  rfl

theorem scale_constant (a : k) (f : MvPowerSeries J k) :
    constantCoeff (scale J a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, scale_coeff, map_zero, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff]

variable [Fintype J] [Fintype σ] {S : System k J σ} {y : σ → MvPowerSeries J k}

theorem System.Solves.scale_eq (h : S.Solves X y) {a : k} (ha : a ≠ 0) (i : σ) :
    let z := fun j => a⁻¹ • scale J (a ^ 2) (y j)
    z i = (∑ j, (a * S.L i j) • X j) +
      ∑ e, (a • MvPolynomial.aeval (fun j => scale J (a ^ 2) (y j)) (S.P i e)) *
        (z e.1 * z e.2) := by
  intro z
  have hz (j : σ) : a • z j = scale J (a ^ 2) (y j) := smul_inv_smul₀ ha _
  apply (smul_right_inj ha).mp
  rw [hz, smul_add, Finset.smul_sum, Finset.smul_sum]
  refine (h.map (scale J (a ^ 2)) i).trans ?_
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.comp_apply, scale_X, smul_smul, smul_smul]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Function.comp_def]
    simp only [← hz e.1, ← hz e.2, smul_mul_assoc, mul_smul_comm]

end
end SectionConjecture.LogBound.InverseChart
