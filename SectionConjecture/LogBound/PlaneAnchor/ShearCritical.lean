import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Simple tangency for the sheared projection

Apply the coefficient-fixing derivation to the curve equation first, and
then to the critical equation. Both calculations are at the same point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open MvPolynomial

private theorem eval_chain (D : Derivation ℚ ℂ ℂ) (v : Fin 2 → ℂ)
    (F : MvPolynomial (Fin 2) ℂ) (hF : ∀ m ∈ F.support, D (F.coeff m) = 0) :
    D (eval v F) = eval v (pderiv 0 F) * D (v 0) + eval v (pderiv 1 F) * D (v 1) := by
  let good (P : MvPolynomial (Fin 2) ℂ) :=
    D (eval v P) = eval v (pderiv 0 P) * D (v 0) + eval v (pderiv 1 P) * D (v 1)
  have step (P) (i : Fin 2) (ih : good P) : good (P * X i) := by
    unfold good at *
    rw [map_mul, eval_X, D.leibniz, ih, pderiv_mul, pderiv_mul]
    fin_cases i <;> simp [pderiv_X, smul_eq_mul] <;> ring
  have mono (c : ℂ) (hc : D c = 0) (m : Fin 2 →₀ ℕ) : good (monomial m c) := by
    induction m using Finsupp.induction₂ with
    | zero =>
      change good (C c)
      simp [good, hc]
    | add_single i n m _ hn ih =>
      rw [monomial_add_single]
      clear hn
      induction n with
      | zero => simpa using ih
      | succ n h =>
        rw [pow_succ, ← mul_assoc]
        exact step _ _ h
  rw [F.as_sum]
  simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m hm => mono _ (hF m hm) m

/-- A critical point on x + s y = a is determined by its image and has
contact order two. The ordinate is the derivative of its critical value. -/
theorem shear_critical (F : MvPolynomial (Fin 2) ℂ) (D : Derivation ℚ ℂ ℂ) (s : ℂ)
    (hs : D s = 1)
    (hF : ∀ m ∈ F.support, D (F.coeff m) = 0)
    (hp : ∀ (i : Fin 2) m, m ∈ (pderiv i F).support → D ((pderiv i F).coeff m) = 0)
    (a y : ℂ) :
    let v := ![a - s * y, y]
    let G := pderiv 1 F - C s * pderiv 0 F
    eval v F = 0 → eval v G = 0 → eval v (pderiv 0 F) ≠ 0 →
      D a = y ∧ eval v (pderiv 1 G - C s * pderiv 0 G) ≠ 0 := by
  intro v G h g hx
  have first : D a = y := by
    have chain := eval_chain D v F hF
    rw [h, map_zero] at chain
    have rel : eval v (pderiv 1 F) = s * eval v (pderiv 0 F) := by
      simpa only [G, map_sub, map_mul, eval_C, sub_eq_zero] using g
    change 0 = _ * D (a - s * y) + _ * D y at chain
    rw [map_sub, D.leibniz, hs, rel, smul_eq_mul, smul_eq_mul] at chain
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hx)
    convert chain.symm using 1
    ring
  refine ⟨first, ?_⟩
  have along (i : Fin 2) :
      D (eval v (pderiv i F)) =
        eval v (pderiv 1 (pderiv i F) - C s * pderiv 0 (pderiv i F)) * D y := by
    rw [eval_chain D v _ (hp i)]
    change _ * D (a - s * y) + _ * D y = _
    rw [map_sub, D.leibniz, first, hs, smul_eq_mul, smul_eq_mul, map_sub, map_mul, eval_C]
    ring
  have second : D (eval v G) =
      eval v (pderiv 1 G - C s * pderiv 0 G) * D y - eval v (pderiv 0 F) := by
    simp only [G, map_sub, pderiv_C_mul, map_mul, eval_C, D.leibniz, hs, smul_eq_mul, along]
    ring
  intro hz
  rw [g, map_zero, hz, zero_mul, zero_sub, eq_comm, neg_eq_zero] at second
  exact hx second

end SectionConjecture.LogBound.PlaneAnchor.Comb
