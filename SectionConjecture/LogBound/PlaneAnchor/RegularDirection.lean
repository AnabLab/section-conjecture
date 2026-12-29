import SectionConjecture.LogBound.PlaneAnchor.BranchTest
import SectionConjecture.LogBound.PlaneAnchor.FreeSlope
import SectionConjecture.LogBound.PlaneAnchor.ShearCritical
import SectionConjecture.LogBound.PlaneAnchor.ShearEquation

/-!
# Simple branch values for the affine projection of a smooth plane curve

Choose the direction before choosing a normalization of the equation.
A derivation fixes the original coefficients and detects tangencies.
The resulting branch test works for every nonzero constant rescaling.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial
open scoped Polynomial.Bivariate
open MvPolynomial (pderiv)

variable (F : MvPolynomial (Fin 2) ℂ)

private theorem shear_branch (D : Derivation ℚ ℂ ℂ) (s : ℂ) (hs : D s = 1)
    (hF : ∀ m ∈ F.support, D (F.coeff m) = 0)
    (hp : ∀ (i : Fin 2) m, m ∈ (pderiv i F).support → D ((pderiv i F).coeff m) = 0)
    (sm : ∀ v, MvPolynomial.eval v F = 0 → MvPolynomial.eval v (pderiv 0 F) = 0 →
      MvPolynomial.eval v (pderiv 1 F) ≠ 0)
    (x y : ℂ) (h : MvPolynomial.eval ![x - s * y,y] F = 0)
    (hc : MvPolynomial.eval ![x - s * y,y] (polar s F) = 0) :
    MvPolynomial.eval ![x - s * y,y] (pderiv 0 F) ≠ 0 ∧ D x = y ∧
      MvPolynomial.eval ![x - s * y,y] (polar s (polar s F)) ≠ 0 := by
  have ne : MvPolynomial.eval ![x - s * y,y] (pderiv 0 F) ≠ 0 := by
    intro e
    apply sm _ h e
    simpa [polar, e] using hc
  exact ⟨ne, shear_critical F D s hs hF hp x y h hc ne⟩

/-- The exceptional directions may include all projection centres on the curve. -/
theorem regular_direction
    (sm : ∀ v, MvPolynomial.eval v F = 0 → MvPolynomial.eval v (pderiv 0 F) = 0 →
      MvPolynomial.eval v (pderiv 1 F) ≠ 0)
    (bad : Finset ℂ) :
    ∃ s ∉ bad, ∀ u : ℂ, u ≠ 0 →
      let P := CC u * shear s F
      0 < P.natDegree → (∀ x : ℂ, (P.map (evalRingHom x)).natDegree = P.natDegree) →
      let B := P.resultant P.derivative P.natDegree (P.natDegree - 1)
      B ≠ 0 ∧ B.resultant B.derivative B.natDegree (B.natDegree - 1) ≠ 0 := by
  classical
  let coeffs (G : MvPolynomial (Fin 2) ℂ) := G.support.image G.coeff
  obtain ⟨s, D, hs, fix⟩ := free_slope
    (bad ∪ (coeffs F ∪ Finset.univ.biUnion fun i => coeffs (pderiv i F)))
  have hF (m) (hm : m ∈ F.support) : D (F.coeff m) = 0 :=
    fix _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)))
  have hp (i : Fin 2) (m) (hm : m ∈ (pderiv i F).support) :
      D ((pderiv i F).coeff m) = 0 := by
    apply fix
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
  have crit := shear_branch F D s hs hF hp sm
  refine ⟨s, fun h => one_ne_zero (hs.symm.trans (fix _ (Finset.mem_union_left _ h))), ?_⟩
  intro u hu P hd full
  apply branch_test P hd full
  intro x f
  have deriv (Q : ℂ[X][Y]) : derivative (CC u * Q) = CC u * Q.derivative := by
    simp [CC, derivative_mul]
  have read (G : MvPolynomial (Fin 2) ℂ) (y) :
      ((CC u * shear s G).map (evalRingHom x)).eval y =
        u * MvPolynomial.eval ![x - s * y,y] G := by
    rw [Polynomial.map_mul, eval_mul, eval_shear]
    simp [CC]
  have test (y) (a : f.eval y = 0) (b : f.derivative.eval y = 0) :
      MvPolynomial.eval ![x - s * y,y] (pderiv 0 F) ≠ 0 ∧ D x = y ∧
      MvPolynomial.eval ![x - s * y,y] (polar s (polar s F)) ≠ 0 := by
    unfold f P at a b
    rw [read] at a
    rw [derivative_map, deriv, derivative_shear, read] at b
    exact crit _ _ ((mul_eq_zero.mp a).resolve_left hu) ((mul_eq_zero.mp b).resolve_left hu)
  intro y a b
  obtain ⟨ne, e, n⟩ := test y a b
  refine ⟨?_, ?_, fun z v w => (test z v w).2.1.symm.trans e⟩
  · unfold P
    rw [eval_mul, show (CC u).eval (C y) = C u from eval_C, derivative_C_mul,
      horizontal_shear, eval_mul, eval_C]
    change u * (shear s (pderiv 0 F)).evalEval x y ≠ 0
    rw [← map_evalRingHom_eval, eval_shear]
    exact mul_ne_zero hu ne
  · unfold f P
    rw [derivative_map, derivative_map, deriv, derivative_shear, deriv, derivative_shear, read]
    exact mul_ne_zero hu n

end SectionConjecture.LogBound.PlaneAnchor.Comb
