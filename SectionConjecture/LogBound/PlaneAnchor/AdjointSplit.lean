import Mathlib.Algebra.MvPolynomial.Degrees

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

/-- Split the numerator into the contributions on the two plane charts.
Assign every term divisible by the second power to the second chart. -/
theorem adjoint_split {A : Type} [CommRing A]
    {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 3 ≤ d)
    (H : MvPolynomial (Fin 2) A) (h : H.totalDegree ≤ d + a + b - 1)
    (away : ∀ m ∈ H.support, a < m 0 ∨ b < m 1) :
    ∃ L R : MvPolynomial (Fin 2) A,
      H = X 0 ^ (a + 1) * L + X 1 ^ (b + 1) * R ∧
      L.totalDegree ≤ d + b - 2 ∧ R.totalDegree ≤ d + a - 2 ∧ L.degreeOf 1 ≤ b := by
  classical
  have hsum : ∀ m : Fin 2 →₀ ℕ, (m.sum fun _ => id) = m 0 + m 1 := fun m => by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
      show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
    rfl
  have hdeg : ∀ m ∈ H.support, m 0 + m 1 ≤ d + a + b - 1 := fun m hm =>
    (hsum m).symm.trans_le ((le_totalDegree hm).trans h)
  refine ⟨∑ m ∈ H.support.filter (fun m => ¬ b < m 1),
      monomial (m - Finsupp.single 0 (a + 1)) (H.coeff m),
    ∑ m ∈ H.support.filter (fun m => b < m 1),
      monomial (m - Finsupp.single 1 (b + 1)) (H.coeff m), ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum, Finset.mul_sum, add_comm]
    have e1 : ∑ m ∈ H.support.filter (fun m => b < m 1),
        X 1 ^ (b + 1) * monomial (m - Finsupp.single 1 (b + 1)) (H.coeff m) =
        ∑ m ∈ H.support.filter (fun m => b < m 1), monomial m (H.coeff m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 := (Finset.mem_filter.1 hm).2
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le]
      intro i
      fin_cases i <;> simp
      omega
    have e2 : ∑ m ∈ H.support.filter (fun m => ¬ b < m 1),
        X 0 ^ (a + 1) * monomial (m - Finsupp.single 0 (a + 1)) (H.coeff m) =
        ∑ m ∈ H.support.filter (fun m => ¬ b < m 1), monomial m (H.coeff m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 := (away m (Finset.mem_filter.1 hm).1).resolve_right (Finset.mem_filter.1 hm).2
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le]
      intro i
      fin_cases i <;> simp
      omega
    rw [e1, e2, Finset.sum_filter_add_sum_filter_not, ← H.as_sum]
  · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
    have hm1 := (Finset.mem_filter.1 hm).2
    have hm0 := (away m (Finset.mem_filter.1 hm).1).resolve_right hm1
    have := hdeg m (Finset.mem_filter.1 hm).1
    rw [hsum]
    simp
    omega
  · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
    have hm1 := (Finset.mem_filter.1 hm).2
    have := hdeg m (Finset.mem_filter.1 hm).1
    rw [hsum]
    simp
    omega
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => degreeOf_le_iff.2 ?_)
    intro n hn
    rw [Finset.mem_singleton.1 (support_monomial_subset hn)]
    have hm1 := (Finset.mem_filter.1 hm).2
    simp
    omega

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
