import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.LinearCombination

/-!
# The strong form of Hensel's lemma

Let `R` be a henselian local ring, `f ∈ R[X]` a polynomial, not necessarily monic, and `a ∈ R` with
`f(a) = f'(a)² m` for some `m` in the maximal ideal. Then `f` has a root `x ≡ a` modulo `f'(a) m`.

Put `b = f'(a)` and write `f(a + T) = f(a) + b T + T² q(T)`. For a unit `z` and `x = a + b m z⁻¹`,
`f(x) = b² m (1 + z⁻¹ + m z⁻² q(b m z⁻¹))`. With `N` the degree of `q`, this vanishes if `z` is a
root of the monic polynomial `Z ^ (N + 2) + Z ^ (N + 1) + m Z ^ N q(b m Z⁻¹)`, which has the simple
root `-1` modulo the maximal ideal.
-/

open IsLocalRing Polynomial

namespace SectionConjecture.Standard

/-- **Hensel's lemma, strong form.** If `f(a) = f'(a)² m` with `m` in the maximal ideal of a
henselian local ring, then `f` has a root congruent to `a` modulo `f'(a) m`. -/
theorem exists_isRoot_of_eval_eq_derivative_sq_mul {R : Type*} [CommRing R] [HenselianLocalRing R]
    (f : R[X]) {a m : R} (hm : m ∈ maximalIdeal R)
    (h : f.eval a = f.derivative.eval a ^ 2 * m) :
    ∃ x, f.IsRoot x ∧ f.derivative.eval a * m ∣ x - a := by
  set b := f.derivative.eval a with hb
  let q := (taylor a f).divX.divX
  have hq (t : R) : f.eval (a + t) = b ^ 2 * m + b * t + t ^ 2 * q.eval t := by
    have h1 := congrArg (eval t) (divX_mul_X_add (taylor a f))
    have h2 := congrArg (eval t) (divX_mul_X_add (taylor a f).divX)
    rw [eval_add, eval_mul, eval_X, eval_C] at h1 h2
    rw [taylor_coeff_zero, h, taylor_eval, add_comm t a] at h1
    rw [coeff_divX, zero_add, taylor_coeff_one, ← hb] at h2
    rw [← h1, ← h2]
    ring
  let N := q.natDegree
  let S : R[X] := ∑ j ∈ Finset.range (N + 1), C (q.coeff j * (b * m) ^ j) * X ^ (N - j)
  have hS : S.natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have hSq {z u : R} (hzu : z * u = 1) : S.eval z * u ^ N = q.eval (b * m * u) := by
    rw [eval_finsetSum, eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [eval_mul, eval_C, eval_pow, eval_X, ← Nat.sub_add_cancel hj', Nat.add_sub_cancel,
      pow_add u, mul_pow]
    calc _ = q.coeff j * (b * m) ^ j * (z * u) ^ (N - j) * u ^ j := by rw [mul_pow z u]; ring
      _ = _ := by rw [hzu, one_pow]; ring
  let G : R[X] := X ^ (N + 2) + (X ^ (N + 1) + C m * S)
  have hG : G.Monic := monic_X_pow_add <| by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_X_pow_le _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · refine degree_le_natDegree.trans_lt ?_
      exact_mod_cast ((natDegree_C_mul_le _ _).trans hS).trans_lt (by omega)
  obtain ⟨z, hz, hz1⟩ := HenselianLocalRing.is_henselian G hG (-1) (by
      have : G.eval (-1) = m * S.eval (-1) := by
        simp only [G, eval_add, eval_pow, eval_X, eval_mul, eval_C]
        ring
      rw [this]
      exact Ideal.mul_mem_right _ _ hm) (by
      have : G.derivative.eval (-1) = (-1) ^ (N + 1) + m * S.derivative.eval (-1) := by
        simp only [G, derivative_add, derivative_X_pow, derivative_C_mul, eval_add, eval_pow,
          eval_X, eval_mul, eval_C]
        push_cast
        ring
      rw [this]
      by_contra hc
      have h1 := sub_mem (show _ ∈ maximalIdeal R from hc)
        (Ideal.mul_mem_right (S.derivative.eval (-1)) _ hm)
      rw [add_sub_cancel_right] at h1
      exact h1 ((isUnit_one.neg).pow _))
  have hzu : IsUnit z := by
    by_contra hc
    have h1 := sub_mem hz1 (show z ∈ maximalIdeal R from hc)
    rw [show z - -1 - z = 1 by ring] at h1
    exact h1 isUnit_one
  obtain ⟨u, hu⟩ := hzu.exists_right_inv
  refine ⟨a + b * m * u, ?_, u, by ring⟩
  have hz' : z ^ (N + 2) + (z ^ (N + 1) + m * S.eval z) = 0 := by
    simpa [G, IsRoot] using hz
  have hz2 : z ^ (N + 1) * u ^ (N + 1) = 1 := by rw [← mul_pow, hu, one_pow]
  have hz3 : 1 + u + m * u ^ 2 * q.eval (b * m * u) = 0 := by
    rw [← hSq hu]
    linear_combination u ^ (N + 2) * hz' - (u + z * u) * hz2 - hu
  rw [IsRoot, hq]
  linear_combination b ^ 2 * m * hz3

end SectionConjecture.Standard
