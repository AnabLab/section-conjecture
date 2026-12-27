import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial Matrix

/-- Scaling a matrix scales the variable of its characteristic polynomial:
`charpoly (x • N) (x * T) = x ^ m * charpoly N T`. -/
private lemma charpoly_smul_comp_C_mul_X {K : Type} [Field K] [Infinite K] {m : ℕ}
    (N : Matrix (Fin m) (Fin m) K) (x : K) :
    (x • N).charpoly.comp (C x * X) = C (x ^ m) * N.charpoly := by
  refine Polynomial.funext fun t => ?_
  have hs : scalar (Fin m) (x * t) - x • N = x • (scalar (Fin m) t - N) := by
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simp [mul_sub]
    · simp [hij]
  rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C, eval_charpoly, eval_charpoly, hs,
    det_smul, Fintype.card_fin]

/-- If `a x = x ^ e * b x⁻¹` for every nonzero `x` of an infinite field, then `a` has degree at
most `e` and its coefficient of `X ^ e` is the constant coefficient of `b`. -/
private lemma natDegree_le_and_coeff_of_eval_inv {K : Type} [Field K] [Infinite K] {a b : K[X]}
    {e : ℕ} (h : ∀ x : K, x ≠ 0 → a.eval x = x ^ e * b.eval x⁻¹) :
    a.natDegree ≤ e ∧ a.coeff e = b.coeff 0 := by
  -- Clear the denominators: `X ^ d * a = X ^ e * reverse b` with `d = natDegree b`.
  have hpoly : X ^ b.natDegree * a = X ^ e * b.reverse := by
    refine eq_of_infinite_eval_eq _ _
      ((Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono fun x hx => ?_)
    have hx : x ≠ 0 := hx.2
    let : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
    have hrev := eval₂_reverse_mul_pow (RingHom.id K) x⁻¹ b
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at hrev
    have hxd : x ^ b.natDegree * x⁻¹ ^ b.natDegree = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    simp only [Set.mem_ofPred_eq, eval_mul, eval_pow, eval_X, h x hx, ← hrev]
    calc x ^ b.natDegree * (x ^ e * (b.reverse.eval x * x⁻¹ ^ b.natDegree))
        = x ^ e * b.reverse.eval x * (x ^ b.natDegree * x⁻¹ ^ b.natDegree) := by ring
      _ = x ^ e * b.reverse.eval x := by rw [hxd, mul_one]
  -- The coefficient of `X ^ e` on the right is the leading coefficient of `b`, so `d ≤ e`.
  have hle : b.natDegree ≤ e := by
    by_contra hlt
    have hc := congrArg (coeff · e) hpoly
    simp only [coeff_X_pow_mul', hlt, ite_false, le_refl, ite_true, Nat.sub_self,
      coeff_zero_reverse] at hc
    simp [leadingCoeff_eq_zero.mp hc.symm] at hlt
  have ha : a = X ^ (e - b.natDegree) * b.reverse := by
    refine mul_left_cancel₀ (pow_ne_zero b.natDegree X_ne_zero) ?_
    rw [hpoly, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
  refine ⟨?_, ?_⟩
  · rw [ha]
    refine natDegree_mul_le.trans ?_
    have := reverse_natDegree_le b
    rw [natDegree_X_pow]
    omega
  · rw [ha, coeff_X_pow_mul', ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hle, coeff_reverse,
      revAt_le le_rfl, Nat.sub_self]

/-- On the overlap the two ordinate matrices describe y and y/x.
Control the total degree of the first equation and recover its homogeneous
part at infinity from the second chart. -/
theorem ordinate_infinity {K : Type} [Field K] [Infinite K] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) K[X])
    (overlap : ∀ x : K, x ≠ 0 → ∃ g : (Matrix (Fin m) (Fin m) K)ˣ,
      A.map (evalRingHom x) =
        g.val * (x • B.map (evalRingHom x⁻¹)) * (g⁻¹).val) :
    ∀ i ≤ m, (A.charpoly.coeff i).natDegree ≤ m - i ∧
      (A.charpoly.coeff i).coeff (m - i) = (B.charpoly.coeff i).coeff 0 := by
  intro i hi
  refine natDegree_le_and_coeff_of_eval_inv fun x hx => ?_
  obtain ⟨g, hg⟩ := overlap x hx
  -- Compare the `i`-th coefficients of `charpoly (x • N) (x * T) = x ^ m * charpoly N T`.
  have hc := congrArg (coeff · i) (charpoly_smul_comp_C_mul_X (B.map (evalRingHom x⁻¹)) x)
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at hc
  rw [← charpoly_units_conj g (x • B.map (evalRingHom x⁻¹)), ← coe_units_inv, ← hg,
    charpoly_map, charpoly_map, coeff_map, coeff_map, coe_evalRingHom, coe_evalRingHom,
    ← pow_sub_mul_pow x hi] at hc
  refine mul_right_cancel₀ (pow_ne_zero i hx) ?_
  rw [hc]
  ring

end SectionConjecture.LogBound.PlaneAnchor
