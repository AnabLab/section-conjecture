import SectionConjecture.Standard.Rosati.EulerPolynomial
import SectionConjecture.Standard.Rosati.EulerGrowth
import SectionConjecture.Standard.Rosati.PositiveDerivative

/-!
# Positivity of the twist polynomial

We compare Euler characteristics on the divisor of a section to prove positivity
of the linear coefficient. This is the geometric step in Milne, *Abelian Varieties*,
Theorems 13.3(b) and 17.3, for the real homomorphism calculus in §2 of
*The Abelian Zilber–Pink Conjecture*.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Filter Polynomial

namespace SectionConjecture.Standard.Rosati

/-- Homogeneity on powers of the twists determines the Euler characteristic of
`L ^ m * M ^ n` even when `m` does not divide `n`. -/
private theorem euler_pow_twist {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProper π] (L M : X.Line) (d : ℕ) (P : Polynomial ℚ)
    (hpow : ∀ a m : ℕ, 0 < m →
      (((L * M ^ a) ^ m).euler π : ℚ) = (m : ℚ) ^ d * P.eval (a : ℚ))
    (m : ℕ) (hm : 0 < m) (n : ℕ) :
    ((L ^ m * M ^ n).euler π : ℚ) = (m : ℚ) ^ d * P.eval ((n : ℚ) / m) := by
  obtain ⟨Q, hQ⟩ := exists_twist_euler_polynomial π (L ^ m) M
  have he : Q.comp (Polynomial.X * C (m : ℚ)) = C ((m : ℚ) ^ d) * P := by
    apply Polynomial.eq_of_eventually_eval_natCast_eq
    refine Eventually.of_forall fun a => ?_
    rw [eval_comp, eval_mul, eval_X, eval_C, ← Nat.cast_mul, hQ, pow_mul, ← mul_pow,
      eval_mul, eval_C, hpow a m hm]
  have h := congrArg (eval ((n : ℚ) / m)) he
  rwa [eval_comp, eval_mul, eval_X, eval_C, div_mul_cancel₀ _ (by positivity), hQ,
    eval_mul, eval_C] at h

/-- A nonzero section of a positive power of `M` with a zero gives a positive linear
term in the Euler polynomial of `L * M ^ n` under the ample power formula, as in
Milne, *Abelian Varieties*, Theorem 17.3. -/
theorem exists_positive_twist_polynomial {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp k) [IsProper π] (L M : X.Line) (d : ℕ) (hL : L.IsAmple)
    (hamp : ∀ a : ℕ, (L * M ^ a).IsAmple)
    (hp : ∀ B : X.Line, B.IsAmple → 0 < B.euler π ∧ ∀ m : ℕ, 0 < m →
      ((B ^ m).euler π : ℚ) = (m : ℚ) ^ d * (B.euler π : ℚ))
    (r : ℕ) (s : X.Raw) (hr : 0 < r) (hs : (M ^ r).Reg s) (hne : s ≠ 0)
    (hn : ∃ x, ¬ IsUnit (s x)) :
    ∃ P : Polynomial ℚ, 0 < P.coeff 0 ∧ 0 < P.coeff 1 ∧
      ∀ n : ℕ, P.eval (n : ℚ) = ((L * M ^ n).euler π : ℚ) := by
  obtain ⟨P, hP⟩ := exists_twist_euler_polynomial π L M
  refine ⟨P, ?_, ?_, hP⟩
  · have h₀ : P.coeff 0 = (L.euler π : ℚ) := by
      simpa [coeff_zero_eq_eval_zero] using hP 0
    rw [h₀]
    exact_mod_cast (hp L hL).1
  have hpow (a m : ℕ) (hm : 0 < m) :
      (((L * M ^ a) ^ m).euler π : ℚ) = (m : ℚ) ^ d * P.eval (a : ℚ) := by
    rw [hP, (hp _ (hamp a)).2 m hm]
  let i := X.cutι s
  obtain ⟨x, hx⟩ := hn
  obtain ⟨y, -⟩ := (hs.cut.mem_range_iff x).mpr hx
  have : Nonempty (X.cut s) := ⟨y⟩
  have hdiff (a m : ℕ) (hm : 0 < m) :
      ((i.lineMap (L * M ^ a) ^ m * i.lineMap (M ^ r)).euler (i ≫ π) : ℚ) =
        (m : ℚ) ^ d * (P.eval ((a : ℚ) + (r : ℚ) / m) - P.eval (a : ℚ)) := by
    have he := hs.cut.euler_line_cut hs (hs.isRegular hne) π ((L * M ^ a) ^ m * M ^ r)
    rw [mul_comm (M ^ r)⁻¹, mul_inv_cancel_right, map_mul, map_pow] at he
    rw [eq_sub_of_add_eq' he.symm, Int.cast_sub, hpow a m hm, mul_pow, ← pow_mul,
      mul_assoc, ← pow_add, euler_pow_twist π L M d P hpow m hm, Nat.cast_add,
      Nat.cast_mul, add_div, mul_div_cancel_right₀ _ (by positivity), mul_sub]
  apply coeff_one_pos_of_bounded_differences P d r hr
  intro a
  obtain ⟨t, c, ht, hb⟩ := eventually_le_euler_twist (i ≫ π) (i.lineMap L)
    (i.lineMap (L * M ^ a)) (i.lineMap (M ^ r)) (hL.pull_affine i) ((hamp a).pull_affine i)
  refine ⟨t, c, ht, ?_⟩
  filter_upwards [hb, eventually_gt_atTop 0] with m h hm
  have hz := hdiff 0 (t * m) (Nat.mul_pos ht hm)
  rw [pow_zero, mul_one, Nat.cast_zero, zero_add] at hz
  rw [← hdiff a m hm, ← hz]
  exact_mod_cast h

end SectionConjecture.Standard.Rosati
