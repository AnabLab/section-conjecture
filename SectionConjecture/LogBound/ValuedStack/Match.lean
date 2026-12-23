import SectionConjecture.LogBound.ValuedStack.Window

/-!
# Column agreement between the two places

Lemma 22.2 (`lem:pivot`). The banks, dimensions, local scales
and gates can be different. Pivot columns use only the original
labels. Equality of the two extra floor scores is needed only for
the assertion about all columns.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open scoped Classical

variable [HasFullValueGroup]

open Pivot

variable {α X : Type} [Fintype X] [DecidableEq X]
  {B : Bank X} {t : ℝ} {A C : Branch α}

namespace Window

variable {Y : Type} [Fintype Y] [DecidableEq Y] {D : Bank Y} {s : ℝ}
  (T : Window B t A C) (U : Window D s A C)
  (L : Bool → (Matrix X X ℂ)ˣ) (Z : Matrix X X ℂ)
  (K : Bool → (Matrix Y Y ℂ)ˣ) (M : Matrix Y Y ℂ)

/-- Both signs use exactly the same original columns in the two places. -/
theorem same_pivot :
    (T.tensorₚ L Z).pivot = (U.tensor K M).pivot ∧
    T.internalₚ.pivot = U.internal.pivot ∧
    (T.tensorₚ L Z).pivot = T.internalₚ.pivot :=
  ⟨rfl, rfl, rfl⟩

/-- Scaled log of the p-adic score recovers the assigned real number. -/
theorem log_valued (ht : 0 < t) (j : Cols A C) :
    t * Real.log (ν (T.scoresₚ j)) = Sum.elim (fun k => (labels A C k).2) T.floor j := by
  rw [scoresₚ, HasFullValueGroup.ν_exp, Real.log_exp, mul_div_cancel₀ _ ht.ne']

omit [HasFullValueGroup] in
/-- Scaled log of the corresponding complex score. -/
theorem log_complex (hs : 0 < s) (j : Cols A C) :
    s * Real.log ‖U.scores j‖ = Sum.elim (fun k => (labels A C k).2) U.floor j := by
  rw [scores, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_exp, mul_div_cancel₀ _ hs.ne']

/-- The pivot scores agree in scaled units independently of the fills. -/
theorem same_pivot_score (ht : 0 < t) (hs : 0 < s) (i : Rows A C) :
    t * Real.log (ν ((T.tensorₚ L Z).score i)) =
      s * Real.log ‖(U.tensor K M).score i‖ := by
  let j : Cols A C := .inl ((A.operands C).j i)
  exact (T.log_valued ht j).trans (U.log_complex hs j).symm

/-- Every word in a fixed column sector has the same scaled score
sum at the two places if the two baseline scores agree as well. -/
theorem same_sector (ht : 0 < t) (hs : 0 < s) (hf : T.floor = U.floor)
    (m : Cols A C → ℕ) :
    ∑ j, (m j : ℝ) * (t * Real.log (ν (T.scoresₚ j))) =
      ∑ j, (m j : ℝ) * (s * Real.log ‖U.scores j‖) := by
  simp only [T.log_valued ht, U.log_complex hs, hf]


end Window

end
end SectionConjecture.LogBound.Stack
