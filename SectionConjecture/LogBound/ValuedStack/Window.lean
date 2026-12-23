import SectionConjecture.LogBound.ValuedStack.Volume
import SectionConjecture.LogBound.Stack.Window

/-!
# The valued scores of the two window programs

Lemma 22.2 (`lem:pivot`), equations (22.2)–(22.3) at p.
The section of the valuation realizes every requested log score.
The pivot columns and all gates are those of the original stack.
Only the scalar multipliers use the valued field.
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

variable (T : Window B t A C)

/-- The valued scalar of each leaf occurrence and each independent fill. -/
def scoresₚ (j : Cols A C) : ℂ :=
  HasFullValueGroup.exp (Sum.elim (fun k => (labels A C k).2) T.floor j / t)

/-- All prescribed columns have nonzero score. -/
theorem scores_neₚ (j : Cols A C) : T.scoresₚ j ≠ 0 :=
  HasFullValueGroup.exp_ne_zero _

/-- Both places use the same size on all original pivot columns. -/
theorem size_scores (j : Cols A C) : ν (T.scoresₚ j) = ‖T.scores j‖ := by
  rw [scoresₚ, HasFullValueGroup.ν_exp, scores, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

variable (L : Bool → (Matrix X X ℂ)ˣ) (Z : Matrix X X ℂ)

/-- The two actual output registers, after conditioning the original rows. -/
def fullₚ : PP (Bool × X) :=
  let e := index A C
  outputs e (raw B T.minor (last e L) (mix e Z) (fills e T.P) T.scoresₚ T.scores_neₚ)

/-- The scored row tensor for the hub calculation. -/
def tensorₚ : Program B (Rows A C) (Cols A C) :=
  let e := index A C
  program B T.minor (last e L) (mix e Z) (fills e T.P) T.scoresₚ T.scores_neₚ

/-- In particular the negative tensor, including its scores, uses
neither the last gates nor a permutation of the outputs. -/
def internalₚ : Program B (Rows A C) (Cols A C) :=
  program B T.minor 1 1 (fills (index A C) T.P) T.scoresₚ T.scores_neₚ

/-- The presentation of the negative tensor itself is independent of L. -/
theorem minusₚ : T.tensorₚ L 0 = T.internalₚ := by
  unfold tensorₚ internalₚ
  dsimp only
  rw [mix_zero]
  have he := negative B T.minor (last (index A C) L) (fills (index A C) T.P)
    T.scoresₚ T.scores_neₚ
  have he' := negative B T.minor 1 (fills (index A C) T.P) T.scoresₚ T.scores_neₚ
  exact (Program.mk.injEq ..).mpr ⟨he.trans he'.symm, rfl, rfl⟩

/-- The same factor multiplies the difference of reduced prices for
both signs, with one fixed presentation of the negative price. -/
theorem priceₚ (b : ValuedVolumeData) (p : ℝ) :
    2 * p * ((T.fullₚ L Z).volₚ b - (T.fullₚ L 0).volₚ b) =
      (Fintype.card (Rows A C) : ℝ) * p *
        ((T.tensorₚ L Z).gen.volₚ b - T.internalₚ.gen.volₚ b) := by
  let e := index A C
  have hi (a : A.E ⊕ C.E) : e (.inr false) ≠ e (.inl a) := e.injective.ne (by simp)
  have h := factorₚ e B T.minor (last e L) (fills e T.P) T.scoresₚ T.scores_neₚ
    _ _ (distinct e) Z hi b p
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← T.minusₚ L]
  unfold fullₚ tensorₚ
  dsimp only
  rw [mix_zero]
  exact h

end Window

end
end SectionConjecture.LogBound.Stack
