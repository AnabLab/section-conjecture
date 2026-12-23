import SectionConjecture.LogBound.ValuedStack.Window
import SectionConjecture.LogBound.Stack.Outputs

/-!
# The solutions of the valued window stack

Equations (22.2)–(22.3), at p. The input variables, their
leaf labels, and the two independent fills are retained through
the reduction. Only their column scores change with the place.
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

variable (T : Window B t A C) (L : Bool → (Matrix X X ℂ)ˣ) (Z : Matrix X X ℂ)
  (v : B.Port (Cols A C) → ℂ)

/-- Synchronize the original operand columns before their leaf gates. -/
def originalsₚ (j : A.L ⊕ C.L) : X → ℂ :=
  (T.gates j).val *ᵥ leaf B T.scoresₚ v (.inl j)

/-- The two extra, independent, scored inputs. -/
def baselinesₚ (b : Bool) : X → ℂ := leaf B T.scoresₚ v (.inr b)

/-- Stacking the two rational lists really does give the matrix fed
to the final gates. -/
theorem run_reportₚ :
    run B T.minor (last (index A C) L) (mix (index A C) Z) (fills (index A C) T.P)
        T.scoresₚ v =
      finish (index A C) L T.P Z (report A C (T.originalsₚ v)) (T.baselinesₚ v) := by
  unfold run minor
  rw [act_embedded]
  rfl

/-- Simultaneous solutions of the two original equations, without
a choice of lifts or any loss at the limit. -/
theorem full_solₚ (z : Bool × X → ℂ) :
    (T.fullₚ L Z).Sol v z ↔
      ∃ x y, A.Sol (T.originalsₚ v ∘ Sum.inl) x ∧ C.Sol (T.originalsₚ v ∘ Sum.inr) y ∧
        T.evaluate L Z x y (T.baselinesₚ v) = z := by
  unfold fullₚ
  dsimp only
  erw [solves, T.run_reportₚ]
  simp only [finish_eq, Bool.forall_bool, finish_left, finish_right]
  constructor
  · rintro ⟨ha, hl, hr⟩
    have h := (report_sol A C (T.originalsₚ v) _ _).mpr ⟨ha, rfl, rfl⟩
    refine ⟨_, _, h.1, h.2, ?_⟩
    funext a
    rcases a with ⟨_|_, i⟩
    · exact congrFun hl i
    · exact congrFun hr i
  · rintro ⟨x, y, hx, hy, rfl⟩
    obtain ⟨ha, rfl, rfl⟩ := (report_sol A C (T.originalsₚ v) x y).mp ⟨hx, hy⟩
    exact ⟨ha, rfl, rfl⟩

end Window

end
end SectionConjecture.LogBound.Stack
