import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Fintype

/-!
# Degree in a fixed set of variables under substitution

If a substitution fixes a set of variables, every term in the
image of a monomial contains at least its original powers of those
variables. There is no restriction on the other substitutions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags

open MvPolynomial

variable {R I : Type} [CommSemiring R] [Fintype I]

/-- Coefficients of lower degree in the selected variables vanish. -/
theorem coeff_eq_zero_of_fixed_variables (s : I → Prop) [DecidablePred s]
    (f : MvPolynomial I R →ₐ[R] MvPolynomial I R)
    (fixes : ∀ i, s i → f (X i) = X i) (m n : I →₀ ℕ)
    (lt : (∑ i, if s i then m i else 0) < ∑ i, if s i then n i else 0) :
    (f (monomial n 1)).coeff m = 0 := by
  let a := Finsupp.equivFunOnFinite.symm (fun i => if s i then n i else 0)
  have hn : ¬a ≤ m := by
    intro he
    apply lt.not_ge
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      simpa [a, hi] using he i
    · exact le_rfl
  have hdiv : monomial a (1 : R) ∣ f (monomial n 1) := by
    rw [monomial_eq, monomial_eq, map_one, one_mul, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    by_cases hi : s i
    · simp [a, hi, fixes i hi]
    · simp [a, hi]
  obtain ⟨p, hp⟩ := hdiv
  rw [hp, coeff_monomial_mul', ite_eq_right hn]

end SectionConjecture.LogBound.PeriodFlags
