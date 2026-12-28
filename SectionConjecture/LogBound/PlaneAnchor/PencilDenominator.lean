import SectionConjecture.LogBound.PlaneAnchor.PlaneFibre

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor

open MvPolynomial OAI.AlgebraicGeometry.ZilberPink.Transport

/-- On the punctured product, clear the denominators in the equation
that cuts out the working chart after the change of coefficients. -/
theorem pencil_denominator {A τ : Type} [CommRing A]
    (k : A →+* ℂ) (F : MvPolynomial (Option τ) A) (a b : τ → ℂ) :
    ∃ (e : ℕ) (Q : MvPolynomial (Option τ) ℂ), ∀ x : Option τ → ℂ, x none ≠ 0 →
      eval x Q = x none ^ e *
        eval₂ k (splice (fun i => (x (some i) - a i - x none * b i) / x none ^ 2) (x none)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, C (k c), ?_⟩
    intro x _
    rw [eval_C, eval₂_C, pow_zero, one_mul]
  | add F G hF hG =>
    obtain ⟨m, P, hP⟩ := hF
    obtain ⟨n, Q, hQ⟩ := hG
    refine ⟨m + n, X none ^ n * P + X none ^ m * Q, ?_⟩
    intro x hx
    simp only [eval_add, eval_mul, eval_pow, eval_X, hP x hx, hQ x hx, eval₂_add,
      pow_add, mul_add, mul_assoc]
    rw [mul_left_comm (x none ^ n) (x none ^ m)]
  | mul_X F i hF =>
    obtain ⟨m, P, hP⟩ := hF
    cases i with
    | none =>
      refine ⟨m, P * X none, ?_⟩
      intro x hx
      simp only [eval_mul, eval_X, hP x hx, eval₂_mul, eval₂_X, splice, mul_assoc]
    | some j =>
      refine ⟨m + 2, P * (X (some j) - C (a j) - X none * C (b j)), ?_⟩
      intro x hx
      simp only [eval_mul, map_sub, eval_X, eval_C, hP x hx, eval₂_mul, eval₂_X,
        splice, pow_add, mul_assoc]
      rw [mul_left_comm (x none ^ 2), mul_div_cancel₀ _ (pow_ne_zero 2 hx)]

end SectionConjecture.LogBound.PlaneAnchor
