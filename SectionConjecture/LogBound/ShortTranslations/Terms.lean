import SectionConjecture.LogBound.ShortTranslations.Evaluation
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Bounded-degree falling factorials over a coefficient ring

Sections 14 and 16, Addendum `lem:affine`. The relations require no divisions in the coefficient ring.
-/

namespace SectionConjecture.LogBound.ShortTranslations

noncomputable section

open Ranks DigitBlocks
variable {h d b l w : ℕ}
open MvPolynomial

variable {R : Type} [CommRing R]

/-- The next exponent in a chosen direction. -/
def step (μ : Request h d) (i : Fin h) : Request h (d + 1) where
  exp j := μ.exp j + if j = i then 1 else 0
  bound := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Nat.add_le_add_right μ.bound 1

/-- In a single variable, moving one step up the basis
multiplies by that variable minus the previous index. -/
theorem step_term (μ : Request h d) (i : Fin h) (z : Fin h → R) :
    term z (step μ i).exp = term z μ.exp * (z i - (μ.exp i : R)) := by
  have eq (k : Fin h) :
      (∏ j ∈ Finset.range ((step μ i).exp k), (z k - j)) =
        (∏ j ∈ Finset.range (μ.exp k), (z k - j)) *
          if k = i then (z i - μ.exp i) else 1 := by
    by_cases he : k = i
    · subst k
      simp only [step, ite_true, Finset.prod_range_succ]
    · simp [step, he]
  simp only [term, eq, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- The degree bound of one coordinate, including over a
trivial coefficient ring. -/
theorem variable_degree (i : Fin h) :
    (X i : MvPolynomial (Fin h) R).totalDegree ≤ 1 := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    rw [Subsingleton.elim (X i : MvPolynomial (Fin _) R) 0, totalDegree_zero]
    exact Nat.zero_le _
  | inr h => exact (totalDegree_X i).le

/-- The same cutoff is valid for any affine arguments. -/
theorem term_degree {z : Fin h → MvPolynomial (Fin h) R}
    (hz : ∀ i, (z i).totalDegree ≤ 1) (μ : Request h d) :
    (term z μ.exp).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ μ.bound)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (μ.exp i), 1 := by
      exact Finset.sum_le_sum fun j _ =>
        (by rw [← C_eq_coe_nat (R := R)]; exact (totalDegree_sub_C_le _ _).trans (hz i))
    _ = _ := by simp

/-- The submodule spanned by the falling factorials below the
given total degree cutoff, inclusive. -/
def span (R : Type) [CommRing R] (h d : ℕ) :
    Submodule R (MvPolynomial (Fin h) R) :=
  Submodule.span R (Set.range (fun μ : Request h d => term X μ.exp))

/-- The old terms can still be used one step higher. -/
theorem weaken (μ : Request h d) :
    term X μ.exp ∈ span R h (d + 1) :=
  Submodule.subset_span ⟨⟨μ.exp, μ.bound.trans (Nat.le_succ d)⟩, rfl⟩

/-- Multiplication by one variable takes the span at degree d
to the span at degree d+1 over the same ring. -/
theorem mul_var {P : MvPolynomial (Fin h) R} (hp : P ∈ span R h d) (i : Fin h) :
    P * X i ∈ span R h (d + 1) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨μ, rfl⟩ := hp
    have e : term X μ.exp * X i =
        term X (step μ i).exp + (μ.exp i : R) • (term X μ.exp : MvPolynomial (Fin h) R) := by
      rw [step_term, mul_sub, smul_eq_C_mul, C_eq_coe_nat, mul_comm (μ.exp i : MvPolynomial _ R),
        sub_add_cancel]
    rw [e]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨step μ i, rfl⟩)
      (Submodule.smul_mem _ _ (weaken μ))
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ih' => rw [add_mul]; exact Submodule.add_mem _ ih ih'
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

end
end SectionConjecture.LogBound.ShortTranslations
