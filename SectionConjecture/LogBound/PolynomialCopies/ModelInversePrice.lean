import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagNormBounds

/-!
# Inverse price of a packed Taylor matrix

The shear is inverted before applying the inverse translation. A fixed
coefficient bound on the lifts thus costs a power depending on the
shape alone. This includes the zero shear used by the dormant tape.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PolynomialCopies

open OAI.NumberTheory.Transcendence PadicSchanuel.Polylogarithm Matrix
open scoped Matrix.Norms.Operator

/-- Bound the inverse without estimating cofactors or a determinant. -/
theorem model_inverse_price (s : Shape) :
    ∃ N : ℕ, ∀ H : ℝ, 2 ≤ H → ∀ {v : s.Q → ℂ} {F : s.Lifts ℂ}, ‖v‖ ≤ H →
      (∀ o i m, ‖(F o i).coeff m‖ ≤ 2) →
      ∀ i j, ‖((s.model v F).val)⁻¹ i j‖ ≤ H ^ N := by
  obtain ⟨K, _, cross⟩ := s.bound_crossMatrix
  obtain ⟨C, trans⟩ := s.bound_transMat
  obtain ⟨D, bound⟩ := pow_unbounded_of_one_lt
    (‖(1 : Matrix s.Wire s.Wire ℂ)‖ + K * 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨D + C, ?_⟩
  intro H hH v F hv hF i j
  have hs : ‖s.shearMat F‖ ≤ H ^ D := by
    rw [s.shearMat_eq]
    exact (norm_add_le _ _).trans ((add_le_add le_rfl (cross (by norm_num : (0 : ℝ) ≤ 2) hF)).trans
      (bound.le.trans (pow_le_pow_left₀ (by norm_num) hH _)))
  have ht : ‖s.transMat (-v)‖ ≤ H ^ C := trans H hH (by rwa [norm_neg])
  have eq : ((s.model v F).val)⁻¹ = ((s.model v F)⁻¹).val :=
    Matrix.inv_eq_left_inv (s.model v F).inv_val
  refine (entry_le_opNorm _ i j).trans ?_
  rw [eq, Shape.model, _root_.mul_inv_rev, ← s.shear_neg, neg_neg, ← s.trans_neg,
    Units.val_mul, s.val_shear, s.val_trans, pow_add]
  exact (norm_mul_le _ _).trans
    (mul_le_mul hs ht (norm_nonneg _) ((norm_nonneg _).trans hs))

/-- A Taylor column within one of a small physical column has
coefficient bound two, with no dependence on the chosen lift. -/
theorem model_inverse_near (s : Shape) :
    ∃ N : ℕ, ∀ H : ℝ, 2 ≤ H → ∀ {v : s.Q → ℂ} {F G : s.Lifts ℂ}, ‖v‖ ≤ H →
      (∀ o i m, ‖(F o i).coeff m‖ ≤ 1) →
      (∀ o i m, dist ((F o i).coeff m) ((G o i).coeff m) ≤ 1) →
      ∀ i j, ‖((s.model v G).val)⁻¹ i j‖ ≤ H ^ N := by
  obtain ⟨N, bound⟩ := model_inverse_price s
  refine ⟨N, ?_⟩
  intro H hH v F G hv small near
  refine bound H hH hv fun o i m => ?_
  have tri := dist_triangle ((G o i).coeff m) ((F o i).coeff m) 0
  rw [dist_zero_right, dist_zero_right, dist_comm] at tri
  linarith only [tri, small o i m, near o i m]

end SectionConjecture.LogBound.PolynomialCopies
