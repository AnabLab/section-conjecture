import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The highest possible homogeneous component of a plane Jacobian

The formulas use upper bounds on the degrees, so they also apply when the
component at the indicated degree vanishes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

/-- Only the components at the two degree bounds contribute to their sum in a product. -/
theorem top_mul {P Q : MvPolynomial (Fin 2) ℂ} {m n : ℕ}
    (hp : P.totalDegree ≤ m) (hq : Q.totalDegree ≤ n) :
    homogeneousComponent (m + n) (P * Q) =
      homogeneousComponent m P * homogeneousComponent n Q := by
  refine Eq.trans ?_ (homogeneousComponent_eq_self
    ((homogeneousComponent_isHomogeneous m P).mul (homogeneousComponent_isHomogeneous n Q)))
  ext1 k
  rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
  split_ifs with hk
  · rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    have hab' : a + b = k := Finset.mem_antidiagonal.mp hab
    rw [← hab', map_add] at hk
    dsimp only
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases ha : P.coeff a = 0
    · simp [ha]
    by_cases hb : Q.coeff b = 0
    · simp [hb]
    have hma : a.degree ≤ m := (le_totalDegree (mem_support_iff.mpr ha)).trans hp
    have hnb : b.degree ≤ n := (le_totalDegree (mem_support_iff.mpr hb)).trans hq
    rw [ite_eq_left (show a.degree = m by omega), ite_eq_left (show b.degree = n by omega)]
  · rfl

private lemma top_pderiv {P : MvPolynomial (Fin 2) ℂ} {m : ℕ}
    (hm : 0 < m) (hp : P.totalDegree ≤ m) (i : Fin 2) :
    (pderiv i P).totalDegree ≤ m - 1 ∧
      homogeneousComponent (m - 1) (pderiv i P) = pderiv i (homogeneousComponent m P) := by
  constructor
  · apply Finset.sup_le
    intro a ha
    rw [mem_support_iff, coeff_pderiv] at ha
    have h : (a + Finsupp.single i 1).degree ≤ m :=
      (le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ha))).trans hp
    rw [map_add, Finsupp.degree_single] at h
    change a.degree ≤ m - 1
    omega
  · ext1 a
    simp only [coeff_homogeneousComponent, coeff_pderiv, map_add Finsupp.degree,
      Finsupp.degree_single,
      show a.degree + 1 = m ↔ a.degree = m - 1 by omega, ite_mul, zero_mul]

/-- The degree bound and the component of the Jacobian at that bound for C2.3. -/
theorem top_jacobian {H F : MvPolynomial (Fin 2) ℂ} {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hh : H.totalDegree ≤ m) (hf : F.totalDegree ≤ d) :
    let J := pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F
    J.totalDegree ≤ m + d - 2 ∧
      homogeneousComponent (m + d - 2) J =
        pderiv 0 (homogeneousComponent m H) * pderiv 1 (homogeneousComponent d F) -
        pderiv 1 (homogeneousComponent m H) * pderiv 0 (homogeneousComponent d F) := by
  have hH := top_pderiv hm hh
  have hF := top_pderiv hd hf
  dsimp only
  rw [show m + d - 2 = (m - 1) + (d - 1) by omega]
  constructor
  · exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (Nat.add_le_add (hH 0).1 (hF 1).1))
      ((totalDegree_mul _ _).trans (Nat.add_le_add (hH 1).1 (hF 0).1)))
  · rw [map_sub, top_mul (hH 0).1 (hF 1).1, top_mul (hH 1).1 (hF 0).1,
      (hH 0).2, (hF 1).2, (hH 1).2, (hF 0).2]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
