import SectionConjecture.LogBound.Complexity.Expansion

/-!
# The coefficient ℓ¹ estimate of Lemma 12.2

First bound the sum of absolute values of the coefficients by the
sum over the uncollected terms. The resulting exponential bound
becomes linear in the leaf count after taking logarithms.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Complexity

noncomputable section

variable {k σ : Type} [Field k] {S : Set k} {p : MvPolynomial σ k} {N : ℕ}

/-- Sum of the absolute values of all coefficients, at one place. -/
def mass (v : AbsoluteValue k ℝ) (p : MvPolynomial σ k) :=
  ∑ d ∈ p.support, v (AddMonoidAlgebra.coeff p d)

namespace Expansion

variable (E : Expansion S p N)

/-- Read off a coefficient from the uncollected expansion. -/
theorem read [DecidableEq σ] (d : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff p d = ∑ i, if E.index i = d then E.value i else 0 := by
  have h := congrArg (fun z : MvPolynomial σ k => AddMonoidAlgebra.coeff z d) E.sum
  exact h.trans (by simp only [MvPolynomial.coeff_sum, coeff_monomial])

/-- Combining like terms can only decrease the sum of absolute values. -/
theorem mass_le (v : AbsoluteValue k ℝ) : mass v p ≤ ∑ i, v (E.value i) := by
  classical
  have hd (d) : v (AddMonoidAlgebra.coeff p d) ≤
      ∑ i, if E.index i = d then v (E.value i) else 0 := by
    rw [E.read]
    refine (v.sum_le _ _).trans ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  unfold mass
  refine (Finset.sum_le_sum (fun d _ => hd d)).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_ite_eq]
  split
  · exact le_rfl
  · exact v.nonneg _

include E in
/-- The exponential coefficient bound before clearing denominators. -/
theorem bound (v : AbsoluteValue k ℝ) (B : ℝ) (hb : 1 ≤ B) (hs : ∀ x ∈ S, v x ≤ B) :
    mass v p ≤ (2 * B) ^ N := by
  refine (E.mass_le v).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => E.size v B hb hs i)).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast E.count)
    (pow_nonneg (le_trans zero_le_one hb) _)

end Expansion

end
end SectionConjecture.LogBound.Complexity
