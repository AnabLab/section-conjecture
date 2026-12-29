import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Pochhammer
import StacksFrontier.RingTheory.HilbertFunction.Numerical
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic

/-!
# Euler characteristics of twists

On a proper scheme over a field, the Euler characteristic of `L ⊗ M^n` is polynomial in `n`.
This gives the polynomial used in the Rosati positivity argument of Milne, *Abelian Varieties*,
Theorem 17.3, for the real homomorphism calculus in §2 of *The Abelian Zilber–Pink Conjecture*.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Polynomial

namespace SectionConjecture.Standard.Rosati

/-- Each forward difference raises the dimension threshold for vanishing by one. -/
private theorem fwdDiff_twist_eq_zero {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (L M : X.Line) {e : X.Mod → ℤ} {i : ℕ} (he : ModSh.DimInvariant e i)
    (r : ℕ) (hd : L.toMod.DimLT (i + r)) :
    (fwdDiff 1)^[r] (fun n : ℕ => (e (L * M ^ n).toMod : ℚ)) 0 = 0 := by
  induction r generalizing i e with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, mul_one, he.zero L.vb.fp hd, Int.cast_zero]
  | succ r ih =>
    have step : fwdDiff 1 (fun n : ℕ => (e (L * M ^ n).toMod : ℚ)) =
        fun n : ℕ => ((ModSh.diff e M (L * M ^ n).toMod : ℤ) : ℚ) := by
      funext n
      rw [fwdDiff, pow_succ, ← mul_assoc, mul_comm (L * M ^ n) M, ModSh.diff,
        ← LineBundle.toMod_mul, Int.cast_sub]
    rw [Function.iterate_succ_apply, step]
    apply ih (he.diff M)
    rwa [Nat.succ_add]

/-- The degree of the Gregory–Newton polynomial is bounded by the dimension. -/
theorem exists_twist_euler_polynomial_of_dim_le {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Sp k) [IsProper f] {d : ℕ} (hd : Order.krullDim X ≤ d) (L M : X.Line) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧ ∀ n : ℕ, P.eval (n : ℚ) = ((L * M ^ n).euler f : ℚ) := by
  have := f.noetherian_dom
  let a : ℕ → ℚ := fun n => ((L * M ^ n).euler f : ℚ)
  have vanish (r : ℕ) (hr : d < r) : (fwdDiff 1)^[r] a 0 = 0 := by
    apply fwdDiff_twist_eq_zero L M (ModSh.dimInvariant_euler f)
    rw [Nat.zero_add]
    exact fun x hx => ModSh.dimLT_of_krullDim hd L.toMod x ((Nat.cast_le.mpr hr).trans hx)
  refine ⟨∑ r ∈ Finset.range (d + 1),
    descPochhammer ℚ r * C ((r.factorial : ℚ)⁻¹) * C ((fwdDiff 1)^[r] a 0), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    apply (natDegree_mul_C_le _ _).trans
    apply (natDegree_mul_C_le _ _).trans
    rw [descPochhammer_natDegree]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  intro n
  have hn : a n = ∑ r ∈ Finset.range (n + 1), (n.choose r : ℚ) * (fwdDiff 1)^[r] a 0 := by
    simpa only [nsmul_eq_mul, Nat.cast_id, mul_one, zero_add] using
      shift_eq_sum_fwdDiff_iter 1 a n 0
  refine Eq.trans ?_ hn.symm
  simp only [eval_finsetSum, eval_mul, eval_C, ← div_eq_mul_inv,
    ← Nat.cast_choose_eq_descPochhammer_div]
  apply Finset.sum_congr_of_eq_on_inter
  · intro r _ hr
    have h : n < r := Nat.not_lt.mp (Finset.mem_range.not.mp hr)
    rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  · intro r _ hr
    have h : d < r := Nat.not_lt.mp (Finset.mem_range.not.mp hr)
    rw [vanish r h, mul_zero]
  · exact fun _ _ _ => rfl

/-- The Gregory–Newton polynomial computes the Euler characteristic of every nonnegative twist
of a line bundle on a proper scheme over a field. -/
theorem exists_twist_euler_polynomial {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Sp k) [IsProper f] (L M : X.Line) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, P.eval (n : ℚ) = ((L * M ^ n).euler f : ℚ) := by
  obtain ⟨d, hd⟩ := f.exists_krullDim_le
  obtain ⟨P, -, hP⟩ := exists_twist_euler_polynomial_of_dim_le f hd L M
  exact ⟨P, hP⟩

open Filter in
/-- If scaling a sum scales its first term with the full dimension exponent,
the second term does not change its Euler characteristic. Applied to a
biextension and a twist from the base, the scaling comes from multiplication
on the first factor. -/
theorem euler_add_eq_of_scaling {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProper π] {n : ℕ} (hDim : Order.krullDim X ≤ n) (T U : X.Pic)
    (hscale : ∀ m : ℕ, 0 < m →
      (m • (T + U)).euler π = (m : ℤ) ^ n * (T + m • U).euler π) :
    (T + U).euler π = T.euler π := by
  obtain ⟨P, hd, hP⟩ := exists_twist_euler_polynomial_of_dim_le π hDim 1 (T + U).rep
  obtain ⟨Q, hQ⟩ := exists_twist_euler_polynomial π T.rep U.rep
  have hQ' (m : ℕ) : Q.eval (m : ℚ) = ((T + m • U).euler π : ℚ) := by
    rw [hQ, ← Scheme.Pic.euler_pic, X.pic_mul, X.pic_pow, X.pic_rep, X.pic_rep]
  have he : P = Polynomial.X ^ n * Q := by
    apply Polynomial.eq_of_eventually_eval_natCast_eq
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [hP, one_mul, ← Scheme.Pic.euler_pic, X.pic_pow, X.pic_rep, hscale m hm,
      eval_mul, eval_pow, eval_X, hQ', Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hdeg : Q.natDegree = 0 := by
    by_cases h : Q = 0
    · rw [h, natDegree_zero]
    rw [he, natDegree_X_pow_mul _ h] at hd
    omega
  have h := (hQ' 1).symm.trans ((show Q.eval (↑(1 : ℕ) : ℚ) = Q.eval (↑(0 : ℕ) : ℚ) by
    rw [eq_C_of_natDegree_eq_zero hdeg, eval_C, eval_C]).trans (hQ' 0))
  rw [one_smul, zero_smul, add_zero] at h
  exact_mod_cast h

end SectionConjecture.Standard.Rosati
