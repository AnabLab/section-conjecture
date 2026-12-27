import SectionConjecture.LogBound.InverseChart.Segments
import SectionConjecture.LogBound.InverseChart.ScaledSystem

/-!
# The coefficient induction for the inverse

Trperiod 779–795. Prove a single subring assertion for the
coefficients to use both for integrality and for descent to
the chosen number field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart.System

noncomputable section

open MvPowerSeries

variable {k J σ : Type} [Field k] [Fintype J] [Fintype σ] {S : System k J σ}
  {y : σ → MvPowerSeries J k}

theorem Solves.cleared (h : S.Solves X y) (h₀ : ∀ i, constantCoeff (y i) = 0)
    {a : k} (ha : a ≠ 0) (A : Subring k) (ha' : a ∈ A)
    (hL : ∀ i j, a * S.L i j ∈ A)
    (hP : ∀ i e d, d ∈ (S.P i e).support → a * (S.P i e).coeff d ∈ A) (i : σ) (d : J →₀ ℕ) :
    coeff d (a⁻¹ • scale J (a ^ 2) (y i)) ∈ A := by
  let z := fun i => a⁻¹ • scale J (a ^ 2) (y i)
  have hz (i : σ) : constantCoeff (z i) = 0 := by
    unfold z
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff,
      scale_constant, h₀, mul_zero]
  have H (n : ℕ) : ∀ i, z i ∈ segment A n := by
    induction n with
    | zero => exact fun i => segment_zero (hz i)
    | succ n ih =>
      have hy (j : σ) : scale J (a ^ 2) (y j) ∈ segment A n := by
        have e : a • z j = scale J (a ^ 2) (y j) := smul_inv_smul₀ ha _
        rw [← e]; exact segment_smul ha' (ih j)
      intro i
      unfold z
      have hi := h.scale_eq ha i
      dsimp only at hi
      rw [hi]
      refine (segment A (n+1)).add_mem ((segment A (n+1)).sum_mem fun j _ =>
        segment_smul (hL i j) (segment_X j)) ?_
      refine (segment A (n+1)).sum_mem fun e _ => ?_
      exact segment_step (segment_aeval (hP i e) hy) (ih _) (ih _) (hz _) (hz _)
  exact mem_segment_iff.mp (H d.degree i) d le_rfl

theorem Solves.scaled (h : S.Solves X y) (h₀ : ∀ i, constantCoeff (y i) = 0)
    {a : k} (ha : a ≠ 0) (A : Subring k) (ha' : a ∈ A)
    (hL : ∀ i j, a * S.L i j ∈ A)
    (hP : ∀ i e d, d ∈ (S.P i e).support → a * (S.P i e).coeff d ∈ A) (i : σ) (d : J →₀ ℕ) :
    coeff d (scale J (a ^ 2) (y i)) ∈ A := by
  have hc := h.cleared h₀ ha A ha' hL hP i d
  rw [coeff_smul] at hc
  simpa only [mul_inv_cancel_left₀ ha] using A.mul_mem ha' hc

end
end SectionConjecture.LogBound.InverseChart.System
