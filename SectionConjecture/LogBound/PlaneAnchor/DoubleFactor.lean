import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial

/-- Extract the common linear divisor at a single, exactly double root. -/
theorem double_factor (f : ℂ[X]) (b : ℂ)
    (hb : f.eval b = 0) (h₁ : f.derivative.eval b = 0)
    (h₂ : f.derivative.derivative.eval b ≠ 0)
    (uniq : ∀ y : ℂ, f.eval y = 0 → f.derivative.eval y = 0 → y = b) :
    ∃ H J : ℂ[X], f = (X - C b) * H ∧ f.derivative = (X - C b) * J ∧
      H.eval b = 0 ∧ J.eval b ≠ 0 ∧ IsCoprime H J := by
  obtain ⟨H, hH⟩ := dvd_iff_isRoot.mpr (show f.IsRoot b from hb)
  obtain ⟨J, hJ⟩ := dvd_iff_isRoot.mpr (show f.derivative.IsRoot b from h₁)
  have at_root (p q : ℂ[X]) (e : p = (X - C b) * q) :
      p.derivative.eval b = q.eval b := by
    rw [e, derivative_mul, derivative_X_sub_C]
    simp
  have ne : J.eval b ≠ 0 := (at_root _ _ hJ) ▸ h₂
  refine ⟨H, J, hH, hJ, (at_root _ _ hH).symm.trans h₁, ne, ?_⟩
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ H J).2
  intro y
  simp only [coe_aeval_eq_eval]
  by_contra! h
  have e := uniq y (by rw [hH, eval_mul, h.1, mul_zero])
    (by rw [hJ, eval_mul, h.2, mul_zero])
  exact ne (e ▸ h.2)

end SectionConjecture.LogBound.PlaneAnchor.Comb
