/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.LeadingJacobian
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Basic.Complex.Basic

/-!
# Lifting divisibility at infinity

For the leading homogeneous forms in C2, divisibility on the chart `(1,z)`
lifts to the plane when the divisor retains its degree on that chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Polynomial

private lemma natDegree_atInfinity_le {P : MvPolynomial (Fin 2) ℂ} {m : ℕ}
    (hp : P.IsHomogeneous m) : (atInfinity P).natDegree ≤ m := by
  rw [atInfinity, P.as_sum, MvPolynomial.aeval_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun e he ↦ ?_
  simp only [MvPolynomial.aeval_monomial, ← C_eq_algebraMap]
  simp [Finsupp.prod_fintype, Fin.prod_univ_two]
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [hp.degree_eq_sum_deg_support he]
  exact Finsupp.le_degree 1 e

/-- Mathlib homogenizes on the chart `(z,1)`, so we swap the variables. -/
private lemma homogenize_atInfinity {P : MvPolynomial (Fin 2) ℂ} {m : ℕ}
    (hp : P.IsHomogeneous m) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) ((atInfinity P).homogenize m) = P := by
  let s := Equiv.swap (0 : Fin 2) 1
  have hs : (![X, 1] : Fin 2 → ℂ[X]) ∘ s = ![1, X] := by
    funext i
    fin_cases i <;> simp [s]
  have h : MvPolynomial.aeval ![X, 1] (MvPolynomial.rename s P) = atInfinity P := by
    rw [MvPolynomial.aeval_rename, hs, atInfinity]
  rw [homogenize_eq_of_isHomogeneous hp.rename_isHomogeneous h, MvPolynomial.rename_rename,
    show s ∘ s = id from funext (Equiv.swap_apply_self _ _), MvPolynomial.rename_id_apply]

/-- Lift divisibility on the chart at infinity with the degree bound on the quotient. -/
theorem infinity_lift {P F : MvPolynomial (Fin 2) ℂ} {m d : ℕ}
    (hp : P.IsHomogeneous m) (hf : F.IsHomogeneous d)
    (hd : (atInfinity F).natDegree = d) (dv : atInfinity F ∣ atInfinity P) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, P = F * Q ∧ Q.totalDegree ≤ m - d := by
  by_cases hz : atInfinity P = 0
  · refine ⟨0, ?_, by simp⟩
    rw [← homogenize_atInfinity hp, hz, homogenize_zero, map_zero, mul_zero]
  obtain ⟨q, hq⟩ := dv
  rw [hq] at hz
  have hb := natDegree_atInfinity_le hp
  rw [hq, natDegree_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz), hd] at hb
  have hmul := homogenize_mul (atInfinity F) q hd.le (show q.natDegree ≤ m - d by omega)
  rw [Nat.add_sub_of_le (show d ≤ m by omega)] at hmul
  refine ⟨MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (q.homogenize (m - d)), ?_,
    (isHomogeneous_homogenize q).rename_isHomogeneous.totalDegree_le⟩
  rw [← homogenize_atInfinity hp, hq, hmul, map_mul, homogenize_atInfinity hf]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
