import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

private theorem infinity_chart_coefficients {d : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hom : F.IsHomogeneous d) :
    let g := eval₂ Polynomial.C ![Polynomial.X, 0, 1] F
    g.natDegree ≤ d ∧ g.coeff d = eval ![1, 0, 0] F := by
  intro g
  have hsum (m : Fin 3 →₀ ℕ) (hm : m ∈ F.support) : m 0 + m 1 + m 2 = d := by
    simpa only [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_three] using
      (hom.degree_eq_sum_deg_support hm).symm
  have hcoeff (n : ℕ) : g.coeff n =
      ∑ m ∈ F.support, if m 1 = 0 ∧ n = m 0 then F.coeff m else 0 := by
    dsimp only [g]
    rw [eval₂_eq', Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    by_cases h : m 1 = 0 <;> simp [h]
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [hcoeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h := hsum m hm
    have hne : n ≠ m 0 := by omega
    simp [hne]
  · rw [hcoeff, eval_eq']
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Fin.prod_univ_three]
    have h := hsum m hm
    by_cases h₁ : m 1 = 0
    · by_cases h₂ : m 2 = 0
      · have hd : d = m 0 := by omega
        simp [h₁, h₂, hd]
      · have hd : d ≠ m 0 := by omega
        simp [h₁, h₂, hd]
    · simp [h₁]

private theorem eval_infinity_chart (y : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    (eval₂ Polynomial.C ![Polynomial.X, 0, 1] F).eval y = eval ![y, 0, 1] F := by
  change Polynomial.evalRingHom y (eval₂ Polynomial.C ![Polynomial.X, 0, 1] F) =
    eval₂ (RingHom.id ℂ) ![y, 0, 1] F
  rw [eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem derivative_infinity_chart (F : MvPolynomial (Fin 3) ℂ) :
    Polynomial.derivative (eval₂ Polynomial.C ![Polynomial.X, 0, 1] F) =
      eval₂ Polynomial.C ![Polynomial.X, 0, 1] (pderiv 0 F) := by
  let e := eval₂Hom Polynomial.C (![Polynomial.X, 0, 1] : Fin 3 → Polynomial ℂ)
  change Polynomial.derivative (e F) = e (pderiv 0 F)
  induction F using MvPolynomial.induction_on with
  | C a => simp [e]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    have he (j : Fin 3) : e (X j) = ![Polynomial.X, 0, 1] j :=
      eval₂Hom_X' _ _ j
    simp only [pderiv_mul, map_add, map_mul, Polynomial.derivative_mul, hP, he]
    fin_cases i <;> simp [e, pderiv_X, mul_comm, add_comm]

/-- If the restriction to `z = 0`, `x = 1` is separable, the ordinate derivative
is nonzero at each zero in this chart. -/
theorem simple_infinity_of_separable (F : MvPolynomial (Fin 3) ℂ) (p : Polynomial ℂ)
    (hp : p.Separable) (he : ∀ y : ℂ, eval ![y, 0, 1] F = p.eval y)
    (y : ℂ) (hy : eval ![y, 0, 1] F = 0) :
    eval ![y, 0, 1] (pderiv 0 F) ≠ 0 := by
  have h : eval₂ Polynomial.C ![Polynomial.X, 0, 1] F = p :=
    Polynomial.funext fun t => (eval_infinity_chart t F).trans (he t)
  rw [← eval_infinity_chart, ← derivative_infinity_chart, h]
  rw [he] at hy
  exact hp.eval₂_derivative_ne_zero (RingHom.id ℂ) hy

/-- The leading coefficient and derivative resultant test simple
intersection with the line at infinity. Coordinates are [Y,Z,X]. -/
theorem infinity_cut {d : ℕ} (hd : 3 ≤ d) (F : MvPolynomial (Fin 3) ℂ)
    (hom : F.IsHomogeneous d) :
    let g := eval₂ Polynomial.C ![Polynomial.X, 0, 1] F
    (eval ![1, 0, 0] F * Polynomial.resultant g (Polynomial.derivative g) d (d - 1) ≠ 0) ↔
      eval ![1, 0, 0] F ≠ 0 ∧ ∀ y : ℂ, eval ![y, 0, 1] F = 0 →
        eval ![y, 0, 1] (pderiv 0 F) ≠ 0 := by
  intro g
  by_cases h : eval ![1, 0, 0] F ≠ 0
  · have ⟨hle, hcoeff⟩ := infinity_chart_coefficients F hom
    change g.natDegree ≤ d at hle
    change g.coeff d = _ at hcoeff
    have hc : g.coeff d ≠ 0 := hcoeff ▸ h
    have hdeg := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hc
    have hg : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree)
    have hderiv : g.derivative.natDegree ≤ d - 1 := by
      simpa only [hdeg] using Polynomial.natDegree_derivative_le g
    have hres := Polynomial.resultant_eq_prod_eval g g.derivative (d - 1) hderiv
      (IsAlgClosed.splits g)
    rw [hdeg] at hres
    simp only [hres, mul_ne_zero_iff, ne_eq, h,
      pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hg), not_false_eq_true, true_and,
      Multiset.prod_eq_zero_iff, Multiset.mem_map, Polynomial.mem_roots hg,
      Polynomial.IsRoot.def, not_exists, not_and]
    simp only [g, eval_infinity_chart, derivative_infinity_chart]
  · simp [not_ne_iff.mp h]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
