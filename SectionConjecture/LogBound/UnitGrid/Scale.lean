import SectionConjecture.LogBound.UnitGrid.Power

/-!
# Polynomial bounds under translation and rescaling

Lemma 23.3 (`lem:mass`), proof after (23.6). Rescaling by ρ
multiplies a coefficient by exactly ρ raised to its total order.
Translation and rescaling both preserve the degree bound.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {K : Type} [Field K] {n : ℕ}

/-- Shift a polynomial to another centre. -/
theorem degree_shift (x : Fin n → K) (P : MvPolynomial (Fin n) K) :
    (shift x P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [monomial_eq, Finsupp.prod, map_mul, shift_C, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree ha))
  intro i _
  rw [map_pow, shift_X]
  apply (totalDegree_pow _ _).trans
  have h : totalDegree (X i + C (x i)) ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  exact (Nat.mul_le_mul_left _ h).trans_eq (mul_one _)

theorem eval_shift (x y : Fin n → K) (P : MvPolynomial (Fin n) K) :
    eval y (shift x P) = eval (fun i => x i + y i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [shift_X, hp, add_comm]

/-- Substitute ρX for X, written on coefficients. -/
def stretch (ρ : K) (P : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ a ∈ P.support, monomial a (P.coeff a * ρ ^ order a)

theorem degree_stretch (ρ : K) (P : MvPolynomial (Fin n) K) :
    (stretch ρ P).totalDegree ≤ P.totalDegree :=
  totalDegree_finsetSum_le fun _ ha => (totalDegree_monomial_le _ _).trans (le_totalDegree ha)

theorem coeff_stretch (ρ : K) (P : MvPolynomial (Fin n) K) (a : Fin n →₀ ℕ) :
    (stretch ρ P).coeff a = P.coeff a * ρ ^ order a := by
  rw [stretch, MvPolynomial.coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hb
    rw [coeff_monomial, ite_eq_right hb]
  · intro ha
    rw [mem_support_iff, not_ne_iff] at ha
    simp [ha]

theorem eval_stretch (ρ : K) (y : Fin n → K) (P : MvPolynomial (Fin n) K) :
    eval y (stretch ρ P) = eval (fun i => ρ * y i) P := by
  rw [stretch, map_sum, eval_eq _ P]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    mul_assoc, order, Finsupp.sum]

end
end SectionConjecture.LogBound.UnitGrid
