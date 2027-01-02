import SectionConjecture.Phase2.OuterNorm.AtNodes

/-!
# The divided equations at u = 0

In the special fibre one can cancel the common factor J² in the norm
difference and the nonzero derivative of J in the two slope equations.
This leaves the gluing equation on the two components and the equations
for the affine corrections.
-/

namespace SectionConjecture.Phase2.OuterNorm.Unknowns

open Polynomial

variable {k : Type*} [Field k] (f : Unknowns k) {q n d : ℕ} {a b s : k} {J D : k[X]}

private theorem normEq_zero (hq : 2 < q) (J D : k[X]) :
    f.normEq q 0 J D = J ^ 2 *
      (f.P₁ * (f.P₁ + D * f.B) - J ^ (q - 2) * f.H₁ ^ q) := by
  have hq0 : 0 < q := by omega
  have hq1 : q - 1 ≠ 0 := by omega
  have he : J ^ q = J ^ 2 * J ^ (q - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hq.le]
  simp only [normEq, U, P, H, zero_pow hq0.ne', zero_pow hq1, C_0, zero_mul,
    add_zero, mul_pow, he]
  ring

private theorem valueEq_zero (hq : 2 < q) (s : k) :
    (f.valueEq q 0).eval s = 0 ↔ f.c.eval s ^ q = -(f.B.eval s ^ 2) := by
  rw [valueEq, zero_pow (Nat.sub_pos_of_lt hq).ne', C_0, zero_mul, zero_sub,
    eval_sub, eval_neg, eval_pow, eval_pow, sub_eq_zero, eq_comm]

private theorem slopeEq_zero (hq : 2 < q) (hs : J.eval s = 0)
    (hs' : J.derivative.eval s ≠ 0) :
    (f.slopeEq q 0 J D).eval s = 0 ↔
    f.e.eval s * (f.P₁ + (f.P₁ + D * f.B)).eval s =
      q * f.c.eval s ^ (q - 1) * f.H₁.eval s := by
  have hq1 : q - 1 ≠ 0 := by omega
  conv_rhs => rw [← sub_eq_zero, ← mul_eq_zero_iff_left hs']
  apply Iff.of_eq
  congr 1
  simp only [slopeEq, U, P, H, zero_pow hq1, C_0, zero_mul, add_zero,
    map_add, derivative_mul, eval_add, eval_sub, eval_mul, eval_pow, eval_C, hs]
  ring

/-- The special fibre of the square system, apart from the prescribed
sample values. This equivalence also holds when q is zero in k. -/
theorem vanishes_zero_iff (hf : f.Bounded n d) (hq : 2 < q) (hn : n = q - 2 + q * d)
    (hab : a ≠ b) (hD : D.natDegree = d) :
    f.Vanishes q n 0 a b D ↔
      f.P₁ * (f.P₁ + D * f.B) = ((X - C a) * (X - C b)) ^ (q - 2) * f.H₁ ^ q ∧
      (∀ s, s = a ∨ s = b → f.c.eval s ^ q = -(f.B.eval s ^ 2)) ∧
      ∀ s, s = a ∨ s = b → f.e.eval s * (f.P₁ + (f.P₁ + D * f.B)).eval s =
        q * f.c.eval s ^ (q - 1) * f.H₁.eval s := by
  let J := (X - C a) * (X - C b)
  have hJ : J ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b))
  have hj (s : k) (hs : s = a ∨ s = b) : J.eval s = 0 ∧ J.derivative.eval s ≠ 0 := by
    rcases hs with rfl | rfl <;>
      simp [J, derivative_mul, sub_ne_zero.mpr hab, sub_ne_zero.mpr hab.symm]
  constructor
  · intro h
    have he := h.norm hf hq hn hab hD
    rw [normEq_zero _ hq, mul_eq_zero_iff_left hJ, sub_eq_zero] at he
    exact ⟨he, fun s hs ↦ (f.valueEq_zero hq s).mp (h.value s hs), fun s hs ↦
      (f.slopeEq_zero hq (hj s hs).1 (hj s hs).2).mp (h.slope s hs)⟩
  · rintro ⟨he, hv, hs⟩
    refine ⟨fun i ↦ ?_, fun s h ↦ (f.valueEq_zero hq s).mpr (hv s h), fun s h ↦
      (f.slopeEq_zero hq (hj s h).1 (hj s h).2).mpr (hs s h)⟩
    rw [normEq_zero _ hq, he, sub_self, mul_zero, coeff_zero]

end SectionConjecture.Phase2.OuterNorm.Unknowns
