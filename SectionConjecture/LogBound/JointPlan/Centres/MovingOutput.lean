import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul

/-!
# The complex output on the moving columns

The integral tests determine each rational matrix entry. Extending the
matrix identity to the complex numbers keeps the projection to the right
summand and the common scalar.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open scoped Matrix

/-- An integral column test suffices for the complex moving identity. -/
theorem moving_output {I K J : Type} [Fintype I] [Fintype K] [Fintype J]
    (A : Matrix I J ℚ) (B : Matrix J (K ⊕ I) ℤ) (μ : ℚ)
    (test : ∀ y : K ⊕ I → ℤ, A *ᵥ (fun j => ((B *ᵥ y) j : ℚ)) =
      fun i => μ * (y (.inr i) : ℚ)) (y : K ⊕ I → ℂ) :
    A.map (algebraMap ℚ ℂ) *ᵥ (B.map (Int.cast : ℤ → ℂ) *ᵥ y) =
      fun i => (μ : ℂ) * y (.inr i) := by
  classical
  have entry (i : I) (k : K ⊕ I) :
      (A * B.map (Int.cast : ℤ → ℚ)) i k = if Sum.inr i = k then μ else 0 := by
    have h := congrFun (test (Pi.single k 1)) i
    rw [Matrix.mulVec_single_one] at h
    change (A *ᵥ (fun j => (B.col k j : ℚ))) i = _
    rw [h]
    by_cases e : Sum.inr i = k
    · subst k
      simp
    · simp [e]
  have castB : B.map (Int.cast : ℤ → ℂ) =
      (B.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ ℂ) := by
    apply Matrix.ext
    intro j k
    simp only [Matrix.map_apply, map_intCast]
  rw [Matrix.mulVec_mulVec, castB, ← Matrix.map_mul]
  funext i
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single (Sum.inr i)]
  · rw [Matrix.map_apply, entry, ite_eq_left rfl, eq_ratCast]
  · intro k _ e
    rw [Matrix.map_apply, entry, ite_eq_right (Ne.symm e), map_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

end SectionConjecture.LogBound.JointPlan.Centres
