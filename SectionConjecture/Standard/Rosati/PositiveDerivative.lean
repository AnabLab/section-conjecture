import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import StacksFrontier.RingTheory.HilbertFunction.Numerical

/-!
# Positivity of the linear coefficient

The comparison of Euler characteristics on a divisor gives bounds on polynomial differences.
This is the polynomial step in the Rosati positivity argument of Milne, *Abelian Varieties*,
Theorem 17.3, used for the real homomorphism calculus in §2 of *The Abelian Zilber–Pink Conjecture*.
-/

open Filter Polynomial
open scoped Topology

namespace SectionConjecture.Standard.Rosati

/-- The Taylor polynomial with its constant term removed factors out the increment. -/
private theorem eval_sub_eq_mul_divX_taylor (P : Polynomial ℚ) (a x : ℚ) :
    P.eval (a + x) - P.eval a = x * (taylor a P).divX.eval x := by
  have he := congrArg (eval x) (X_mul_divX_add (taylor a P))
  rw [eval_add, eval_mul, eval_X, eval_C, taylor_coeff_zero, taylor_eval, add_comm x a] at he
  exact sub_eq_of_eq_add he.symm

/-- If the positive scaled differences at each natural number are eventually bounded by a
fixed multiple of those at zero with a rescaled step, the linear coefficient is positive. -/
theorem coeff_one_pos_of_bounded_differences (P : Polynomial ℚ) (d r : ℕ) (hr : 0 < r)
    (h : ∀ a : ℕ, ∃ t c : ℕ, 0 < t ∧ ∀ᶠ m : ℕ in atTop,
      0 < (m : ℚ) ^ d * (P.eval ((a : ℚ) + (r : ℚ) / m) - P.eval (a : ℚ)) ∧
      (m : ℚ) ^ d * (P.eval ((a : ℚ) + (r : ℚ) / m) - P.eval (a : ℚ)) ≤
        (c : ℚ) * (((t * m : ℕ) : ℚ) ^ d *
          (P.eval ((r : ℚ) / ((t * m : ℕ) : ℚ)) - P.eval 0))) :
    0 < P.coeff 1 := by
  apply lt_of_not_ge
  intro h₁
  have h₀ : P.derivative.eval 0 ≤ 0 := by rwa [← taylor_coeff_one, taylor_zero]
  -- For positive m this is the secant slope from a to a + r/m.
  let S (a : ℚ) (m : ℕ) := (taylor a P).divX.eval ((r : ℚ) / m)
  have hlim (a : ℚ) : Tendsto (S a) atTop (𝓝 (P.derivative.eval a)) := by
    have he : (taylor a P).divX.eval 0 = P.derivative.eval a := by
      rw [← coeff_zero_eq_eval_zero, coeff_divX, zero_add, taylor_coeff_one]
    rw [← he]
    exact (taylor a P).divX.continuousAt.tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (r : ℚ))
  have hdiff (a : ℚ) (m : ℕ) :
      (m : ℚ) ^ d * (P.eval (a + (r : ℚ) / m) - P.eval a) =
        (m : ℚ) ^ d * ((r : ℚ) / m) * S a m := by
    rw [eval_sub_eq_mul_divX_taylor, mul_assoc]
  have hder : P.derivative = 0 := by
    apply Polynomial.eq_of_eventually_eval_natCast_eq
    refine Eventually.of_forall fun a => ?_
    rw [eval_zero]
    obtain ⟨t, c, ht, hb⟩ := h a
    let k := (c : ℚ) * (t : ℚ) ^ d / t
    have hk : 0 ≤ k := by
      unfold k
      positivity
    have hs : ∀ᶠ m : ℕ in atTop, 0 < S a m ∧ S a m ≤ k * S 0 (t * m) := by
      filter_upwards [hb, eventually_gt_atTop 0] with m hm hm₀
      have hp : 0 < (m : ℚ) ^ d * ((r : ℚ) / m) := by positivity
      have hz := hdiff 0 (t * m)
      rw [zero_add] at hz
      rw [hdiff, hz, mul_pos_iff_of_pos_left hp] at hm
      refine ⟨hm.1, (mul_le_mul_iff_right₀ hp).mp (hm.2.trans_eq ?_)⟩
      rw [Nat.cast_mul, mul_pow, div_mul_eq_div_div_swap]
      unfold k
      ring
    have htend : Tendsto (fun m : ℕ => t * m) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m ht) tendsto_id
    have hu := le_of_tendsto_of_tendsto (hlim a) (((hlim 0).comp htend).const_mul k)
      (hs.mono fun _ hm => hm.2)
    exact le_antisymm (hu.trans (mul_nonpos_of_nonneg_of_nonpos hk h₀))
      (ge_of_tendsto (hlim a) (hs.mono fun _ hm => hm.1.le))
  obtain ⟨_, _, _, hb⟩ := h 0
  obtain ⟨_, hp, _⟩ := hb.exists
  rw [eq_C_of_derivative_eq_zero hder, eval_C, eval_C, sub_self, mul_zero] at hp
  exact (lt_irrefl _) hp

end SectionConjecture.Standard.Rosati
