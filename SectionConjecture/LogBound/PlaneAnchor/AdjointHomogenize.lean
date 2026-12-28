import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

/-- The exponents of the affine monomial obtained from a ternary one on the chart Y = 1. -/
private def chartExp (n : Fin 3 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n 2) + Finsupp.single 1 (n 1)

/-- The exponents of the ternary monomial of degree `d` lifting an affine one. -/
private def liftExp (d : ℕ) (a : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (d - a 0 - a 1) + Finsupp.single 1 (a 1) + Finsupp.single 2 (a 0)

private theorem chartExp_liftExp (d : ℕ) (a : Fin 2 →₀ ℕ) : chartExp (liftExp d a) = a := by
  ext i
  fin_cases i <;> simp [chartExp, liftExp]

private theorem degree_liftExp {d : ℕ} {a : Fin 2 →₀ ℕ} (h : a 0 + a 1 ≤ d) :
    (liftExp d a).degree = d := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp [liftExp]
  omega

private theorem eval_monomial {A : Type} [CommRing A] (n : Fin 3 →₀ ℕ) (c : A) :
    eval₂Hom C ![1, X 1, X 0] (monomial n c) = monomial (chartExp n) c := by
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, one_mul]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
    chartExp, add_comm, mul_one, mul_one]

private theorem coeff_eval {A : Type} [CommRing A] {d : ℕ} {G : MvPolynomial (Fin 3) A}
    (hG : G.IsHomogeneous d) {m : Fin 3 →₀ ℕ} (hm : m.degree = d) :
    (eval₂Hom C ![1, X 1, X 0] G).coeff (chartExp m) = G.coeff m := by
  conv_lhs => rw [G.as_sum, map_sum]
  simp only [eval_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro n hn hnm
    refine ite_eq_right_iff.mpr fun h => absurd ?_ hnm
    have hn' : n.degree = d := by
      rw [Finsupp.degree, hG.degree_eq_sum_deg_support hn]
      rfl
    have h0 := congrArg (fun e => e 0) h
    have h1 := congrArg (fun e => e 1) h
    simp [chartExp] at h0 h1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hn' hm
    ext i
    fin_cases i <;> simp <;> omega
  · intro hm'
    simp [notMem_support_iff.mp hm']

/-- The Y = 1 chart in coordinate order Y,Z,X. The two affine variables are
u = X/Y and v = Z/Y. The homogenization is unique at the given degree. -/
theorem homogenize_y {A : Type} [CommRing A] {d : ℕ}
    (P : MvPolynomial (Fin 2) A) (h : P.totalDegree ≤ d) :
    ∃! F : MvPolynomial (Fin 3) A, F.IsHomogeneous d ∧
      eval₂Hom C ![1, X 1, X 0] F = P := by
  have hsupp : ∀ a ∈ P.support, a 0 + a 1 ≤ d := fun a ha => by
    have := (le_totalDegree ha).trans h
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  set F := ∑ a ∈ P.support, monomial (liftExp d a) (P.coeff a)
  have hF : F.IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (degree_liftExp (hsupp a ha))
  have hFP : eval₂Hom C ![1, X 1, X 0] F = P := by
    simp only [F, map_sum, eval_monomial, chartExp_liftExp]
    exact P.as_sum.symm
  refine ⟨F, ⟨hF, hFP⟩, fun G ⟨hG, hGP⟩ => ?_⟩
  ext m
  by_cases hm : m.degree = d
  · rw [← coeff_eval hG hm, ← coeff_eval hF hm, hGP, hFP]
  · rw [hG.coeff_eq_zero hm, hF.coeff_eq_zero hm]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
