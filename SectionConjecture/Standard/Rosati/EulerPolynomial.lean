import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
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

/-- The Gregory–Newton polynomial computes the Euler characteristic of every nonnegative twist
of a line bundle on a proper scheme over a field. -/
theorem exists_twist_euler_polynomial {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Sp k) [IsProper f] (L M : X.Line) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, P.eval (n : ℚ) = ((L * M ^ n).euler f : ℚ) := by
  have := f.noetherian_dom
  obtain ⟨d, hd⟩ := f.exists_krullDim_le
  let a : ℕ → ℚ := fun n => ((L * M ^ n).euler f : ℚ)
  have vanish (r : ℕ) (hr : d < r) : (fwdDiff 1)^[r] a 0 = 0 := by
    apply fwdDiff_twist_eq_zero L M (ModSh.dimInvariant_euler f)
    rw [Nat.zero_add]
    exact fun x hx => ModSh.dimLT_of_krullDim hd L.toMod x ((Nat.cast_le.mpr hr).trans hx)
  refine ⟨∑ r ∈ Finset.range (d + 1),
    descPochhammer ℚ r * C ((r.factorial : ℚ)⁻¹) * C ((fwdDiff 1)^[r] a 0), ?_⟩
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

end SectionConjecture.Standard.Rosati
