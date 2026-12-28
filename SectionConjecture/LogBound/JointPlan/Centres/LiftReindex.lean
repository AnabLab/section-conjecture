import Mathlib.Data.Matrix.Mul

/-!
# Change of integral coordinates on a split restriction

A local change of paths on the quotient acts on the prescribed columns
and fixes the complement of the restriction. Compose these actions before
reducing any entries modulo a level. See trmark 155–169 and 426–434.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (B : Matrix I J ℤ) (P : Matrix J I ℤ)

/-- Extend the change of coordinates using the fixed integral retraction. -/
def liftReindex (T : Matrix J J ℤ) : Matrix I I ℤ :=
  1 + B * (T - 1) * P

omit [Fintype I] in
theorem liftReindex_one : liftReindex B P 1 = 1 := by
  rw [liftReindex, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem liftReindex_fixed (T : Matrix J J ℤ) (x : I → ℤ) (h : P *ᵥ x = 0) :
    liftReindex B P T *ᵥ x = x := by
  rw [liftReindex, add_mulVec, one_mulVec, ← mulVec_mulVec, h, mulVec_zero, add_zero]

variable {B P} (h : P * B = 1)
include h

theorem liftReindex_columns (T : Matrix J J ℤ) :
    liftReindex B P T * B = B * T := by
  rw [liftReindex, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc _ P, h,
    Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, add_comm, sub_add_cancel]

theorem liftReindex_projection (T : Matrix J J ℤ) :
    P * liftReindex B P T = T * P := by
  rw [liftReindex, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, add_comm, sub_add_cancel]

theorem liftReindex_mul (T U : Matrix J J ℤ) :
    liftReindex B P T * liftReindex B P U = liftReindex B P (T * U) := by
  rw [show liftReindex B P U = 1 + B * (U - 1) * P from rfl, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, liftReindex_columns h, Matrix.mul_assoc B T, Matrix.mul_sub,
    Matrix.mul_one, liftReindex, liftReindex, add_assoc, ← Matrix.add_mul,
    ← Matrix.mul_add, add_comm (T - 1), sub_add_sub_cancel]

/-- An integral change on a direct summand stays unimodular on the whole lattice. -/
def reindexUnit (T : (Matrix J J ℤ)ˣ) : (Matrix I I ℤ)ˣ where
  val := liftReindex B P T.val
  inv := liftReindex B P T.inv
  val_inv := by rw [liftReindex_mul h, T.val_inv, liftReindex_one]
  inv_val := by rw [liftReindex_mul h, T.inv_val, liftReindex_one]

omit h [Fintype I] in
/-- The extension does not raise a marker when the chosen columns,
their retraction and the internal substitution respect the cuts. -/
theorem liftReindex_weights {K : Type} [LinearOrder K] {μ : I → K} {ν : J → K}
    (down : ∀ i j, B i j ≠ 0 → μ i ≤ ν j)
    (back : ∀ j i, P j i ≠ 0 → ν j ≤ μ i)
    {T : Matrix J J ℤ} (low : ∀ i j, T i j ≠ 0 → ν i ≤ ν j) :
    ∀ i j, liftReindex B P T i j ≠ 0 → μ i ≤ μ j := by
  intro i j hij
  apply le_of_not_gt
  intro high
  apply hij
  rw [liftReindex, Matrix.add_apply, Matrix.one_apply_ne (show i ≠ j from
    fun e => high.ne (congrArg μ e.symm)), zero_add, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : P k j = 0
  · rw [hk, mul_zero]
  rw [Matrix.mul_apply]
  suffices (∑ l, B i l * (T - 1) l k) = 0 by rw [this, zero_mul]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : B i l = 0
  · rw [hl, zero_mul]
  have lt : ν k < ν l := (back k j hk).trans_lt (high.trans_le (down i l hl))
  have zero : T l k = 0 := Classical.byContradiction fun hne => lt.not_ge (low l k hne)
  rw [Matrix.sub_apply, zero, Matrix.one_apply_ne (show l ≠ k from
    fun e => lt.ne (congrArg ν e.symm)), sub_self, mul_zero]

end SectionConjecture.LogBound.JointPlan.Centres
