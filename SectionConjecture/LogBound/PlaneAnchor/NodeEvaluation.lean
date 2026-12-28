import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

/-- At a labelled projective point the test on the first variation is
linear and nonzero. Its evaluation formula commutes with base change. -/
theorem node_evaluation (d : ℕ) {A : Type} [CommRing A] [IsDomain A]
    (x : Fin 3 → A) (hx : ∃ i, x i ≠ 0) :
    ∃ D : MvPolynomial (Terms d) A, D ≠ 0 ∧ D.IsHomogeneous 1 ∧
      ∀ {B : Type} [CommRing B] (f : A →+* B) (b : Terms d → B),
        eval₂ f b D = eval (f ∘ x) (form b) := by
  obtain ⟨i, hi⟩ := hx
  refine ⟨∑ m : Terms d, C (m.val.prod fun j k => x j ^ k) * X m, fun h0 => ?_,
    IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_C_mul_X _ _, fun f b => ?_⟩
  · let m₀ : Terms d := ⟨Finsupp.single i d, Finsupp.degree_single i d⟩
    have hD := congrArg (eval₂ (RingHom.id A) fun m => if m = m₀ then 1 else 0) h0
    simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, RingHom.id_apply, mul_ite,
      mul_one, mul_zero, Fintype.sum_ite_eq', m₀, Finsupp.prod_single_index, pow_zero] at hD
    exact pow_ne_zero d hi hD
  · simp only [form, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_finsuppProd, mul_comm]
    simp only [map_pow, Function.comp_apply]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
