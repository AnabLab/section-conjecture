import SectionConjecture.LogBound.Pivot.Shear
import Mathlib.Basic.Complex.Basic

/-!
# Applying the rectangular blocks to full registers

Lemma 22.2 (`lem:pivot`). Work with the original assigned values of all
columns before subtracting the shared equations.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

variable {I J K X : Type} [Fintype X] [Fintype J] [Fintype K]

/-- Apply a rectangular matrix of blocks to a family of register values. -/
def act (A : Matrix I J (Matrix X X ℂ)) (v : J → X → ℂ) (i : I) : X → ℂ :=
  ∑ j, A i j *ᵥ v j

/-- Keep sums in register coordinates. -/
theorem act_add (A D : Matrix I J (Matrix X X ℂ)) (v : J → X → ℂ) :
    act (A + D) v = act A v + act D v := by
  funext i
  simp only [act, Matrix.add_apply, add_mulVec, Finset.sum_add_distrib, Pi.add_apply]

/-- Block multiplication composes the actions, also for rectangular middle factors. -/
theorem act_mul (A : Matrix I K (Matrix X X ℂ)) (D : Matrix K J (Matrix X X ℂ))
    (v : J → X → ℂ) : act (A * D) v = act A (act D v) := by
  funext i
  simp only [act, Matrix.mul_apply, sum_mulVec, Matrix.mulVec_sum, mulVec_mulVec]
  exact Finset.sum_comm

/-- Concatenation is addition on the two restrictions of the input. -/
theorem act_cols (A : Matrix I J (Matrix X X ℂ)) (D : Matrix I K (Matrix X X ℂ))
    (v : J ⊕ K → X → ℂ) :
    act (fromCols A D) v = act A (v ∘ Sum.inl) + act D (v ∘ Sum.inr) := by
  funext i
  simp only [act, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
    Pi.add_apply, Function.comp_apply]

variable [DecidableEq J]

/-- A block diagonal acts one register at a time. -/
theorem act_diag (D : J → Matrix X X ℂ) (v : J → X → ℂ) (i : J) :
    act (diagonal D) v i = D i *ᵥ v i := by
  unfold act
  rw [Finset.sum_eq_single i, diagonal_apply_eq]
  · intro j _ h
    rw [diagonal_apply_ne _ (Ne.symm h), zero_mulVec]
  · simp

variable [DecidableEq X]

/-- The identity acts trivially on the whole family. -/
theorem act_one (v : J → X → ℂ) : act 1 v = v := by
  funext i
  rw [← diagonal_one, act_diag, one_mulVec]

/-- A shear adds the chosen image to its target and leaves every other row alone. -/
theorem act_shear (i j : J) (h : i ≠ j) (Z : Matrix X X ℂ) (v : J → X → ℂ) (k : J) :
    act (Pivot.shear i j h Z).val v k = v k + if i = k then Z *ᵥ v j else 0 := by
  change act (1 + single i j Z) v k = _
  rw [act_add, act_one, Pi.add_apply]
  congr 1
  by_cases hi : i = k
  · subst k
    rw [ite_eq_left rfl, act, Finset.sum_eq_single j, single_apply_same]
    · intro l _ hl
      rw [single_apply_of_col_ne _ _ hl.symm, zero_mulVec]
    · simp
  · rw [ite_eq_right hi, act]
    exact Finset.sum_eq_zero fun l _ => by rw [single_apply_of_row_ne hi, zero_mulVec]

end
end SectionConjecture.LogBound.Stack
