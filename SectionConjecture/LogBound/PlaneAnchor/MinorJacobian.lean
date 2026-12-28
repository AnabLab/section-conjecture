import SectionConjecture.LogBound.PlaneAnchor.FormMinor

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

theorem minor_nonsingular {K : Type} [Field K] {d : ℕ} (hd : 3 ≤ d)
    (F : MvPolynomial (Fin 3) K) (hf : F.IsHomogeneous d)
    (h : (matrix d F).det ≠ 0) (v : Fin 3 → K) (hv : v ≠ 0) :
    ∃ i, eval v (pderiv i F) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hv (funext hne)
  refine h (Matrix.exists_vecMul_eq_zero_iff.mp
    ⟨fun m => eval v (monomial m.val (1 : K)), fun hw => ?_, ?_⟩)
  · have := congrFun hw ⟨Finsupp.single k (bound d), Finsupp.degree_single k _⟩
    simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, one_mul,
      Pi.zero_apply] at this
    exact pow_ne_zero _ hk this
  · funext j
    have hcol : (column d F j).IsHomogeneous (bound d) := by
      have hdeg : (j.val - Finsupp.single (pivot d j.val) (d - 1)).degree + (d - 1)
          = bound d := by
        have e := congrArg Finsupp.degree (tsub_add_cancel_of_le (pivot_le d j))
        rwa [map_add, Finsupp.degree_single, j.property] at e
      rw [← hdeg]
      exact (isHomogeneous_monomial _ rfl).mul (hf.pderiv (i := pivot d j.val))
    have key := congrArg (eval v) (form_coeff hcol)
    rw [column, map_mul, hcon, mul_zero, form, map_sum] at key
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, matrix, Matrix.of_apply]
    rw [← key]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [eval_monomial, column]
    ring

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
