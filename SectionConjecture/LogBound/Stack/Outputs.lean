import SectionConjecture.LogBound.Stack.Window

/-!
# The two operand outputs on the original kernel

Lemma 22.2 (`lem:pivot`), before the volume comparison. The formula
has pointwise quantifiers on the full input and both output registers.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

open Pivot

variable {α X : Type} [Fintype X] [DecidableEq X]
  {B : Bank X} {t : ℝ} {A C : Branch α}

namespace Window

variable (T : Window B t A C) (L : Bool → (Matrix X X ℂ)ˣ) (Z : Matrix X X ℂ)
  (v : B.Port (Cols A C) → ℂ)

/-- Synchronize the original operand columns before their leaf gates. -/
def originals (j : A.L ⊕ C.L) : X → ℂ :=
  (T.gates j).val *ᵥ leaf B T.scores v (.inl j)

/-- The two extra, independent, scored inputs. -/
def baselines (b : Bool) : X → ℂ := leaf B T.scores v (.inr b)

/-- Stacking the two rational lists really does give the matrix fed
to the final gates. -/
theorem run_report :
    run B T.minor (last (index A C) L) (mix (index A C) Z) (fills (index A C) T.P)
        T.scores v =
      finish (index A C) L T.P Z (report A C (T.originals v)) (T.baselines v) := by
  unfold run minor
  rw [act_embedded]
  rfl

/-- The two output values after the last gates, the shear and both fills. -/
def evaluate (x y : X → ℂ) (f : Bool → X → ℂ) : Bool × X → ℂ
  | (false, i) => ((L false).val *ᵥ x + Z *ᵥ ((L true).val *ᵥ y) +
      (L false).val *ᵥ (T.P false *ᵥ f false)) i
  | (true, i) => ((L true).val *ᵥ y + (L true).val *ᵥ (T.P true *ᵥ f true)) i

/-- Simultaneous solutions of the two original equations, without
a choice of lifts or any loss at the limit. -/
theorem full_sol (z : Bool × X → ℂ) :
    (T.full L Z).Sol v z ↔
      ∃ x y, A.Sol (T.originals v ∘ Sum.inl) x ∧ C.Sol (T.originals v ∘ Sum.inr) y ∧
        T.evaluate L Z x y (T.baselines v) = z := by
  unfold full
  dsimp only
  erw [solves, T.run_report]
  simp only [finish_eq, Bool.forall_bool, finish_left, finish_right]
  constructor
  · rintro ⟨ha, hl, hr⟩
    have h := (report_sol A C (T.originals v) _ _).mpr ⟨ha, rfl, rfl⟩
    refine ⟨_, _, h.1, h.2, ?_⟩
    funext a
    rcases a with ⟨_|_, i⟩
    · exact congrFun hl i
    · exact congrFun hr i
  · rintro ⟨x, y, hx, hy, rfl⟩
    obtain ⟨ha, rfl, rfl⟩ := (report_sol A C (T.originals v) x y).mp ⟨hx, hy⟩
    exact ⟨ha, rfl, rfl⟩

end Window

end
end SectionConjecture.LogBound.Stack
