import SectionConjecture.LogBound.InternalSheets.Holo
import SectionConjecture.LogBound.Stack.Window
import SectionConjecture.LogBound.Scored.Family

/-!
# The negative row is holomorphic in the gates

Lemma 22.4 (`lem:fixed5`), proof of (a), with the reduced matrix (22.3) of Lemma 22.2
(`lem:pivot`). On a marked open set the leaf gates are holomorphic, the projections of the
fills too, and the scores are fixed. The negative row `Stack.Window.internal` is
`V_J⁻¹ (C_J⁻¹ ⊗ 1) [(C ⊗ 1) V | D]` with its scores restored. It inverts no minor that
depends on the evaluation: `C_J` is a fixed rational matrix and `V_J` is a product of gates.
So its entries are holomorphic, and it is one branch `Scored.Family` of the scored row on
that open set. The inverse gates need no hypothesis of their own (`Holo.inv`).
-/

open Matrix

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot
open scoped Classical

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}

/-- Window data that vary holomorphically on `V`. The leaf gates and the projections of
the two fills are entrywise holomorphic. The two baseline scores don't move, like the
scores of the leaves, which only depend on the fixed terms. -/
structure Regular (W : E → Window B t A C) (V : Set E) : Prop where
  gates : ∀ l, Holo V fun z => ((W z).gates l).val
  proj : ∀ b, Holo V fun z => (W z).P b
  floor : ∀ z ∈ V, ∀ z' ∈ V, (W z).floor = (W z').floor

/-- The negative row is the reduced matrix of (22.3) with its scores restored, and it
contains neither last gate. -/
theorem internal_A (T : Window B t A C) :
    T.internal.A = block B T.scores (T.minor.internal (Stack.fills (index A C) T.P)) :=
  negative B T.minor 1 (Stack.fills (index A C) T.P) T.scores T.scores_ne

namespace Regular

variable {W : E → Window B t A C} (h : Regular W V)
include h

/-- The inverse of the selected columns is `V_J⁻¹ (C_J⁻¹ ⊗ 1)`: inverse gates times a fixed
rational matrix. -/
theorem minor_inv : BlockHolo V fun z => (W z).minor.Q.inv := by
  intro i k
  have he (z : E) : (W z).minor.Q.inv i k =
      ((A.operands C).map (Rat.castHom ℂ)).Q.inv i k •
        ((W z).gates (((A.operands C).map (Rat.castHom ℂ)).j i)).inv :=
    Frame.inverse _ _ i k
  simp only [he]
  exact (Holo.inv (h.gates _)).smul _

/-- The original columns are `(C ⊗ 1) V`, gates times fixed rational entries. -/
theorem minor_A : BlockHolo V fun z => (W z).minor.A := by
  intro k l
  change Holo V fun z => ((A.operands C).map (Rat.castHom ℂ)).A k l • ((W z).gates l).val
  exact (h.gates l).smul _

/-- The two fills carry the projections and are zero on the equation rows. -/
theorem fills_holo : BlockHolo V fun z => Stack.fills (index A C) (W z).P := by
  intro k b
  cases hk : (index A C).symm k with
  | inl a =>
    have he (z : E) : Stack.fills (index A C) (W z).P k b = 0 := by
      rw [Stack.fills, Matrix.of_apply, hk]
      rfl
    simp only [he]
    exact Holo.zero
  | inr c =>
    have he (z : E) : Stack.fills (index A C) (W z).P k b = if c = b then (W z).P c else 0 := by
      rw [Stack.fills, Matrix.of_apply, hk]
      exact Matrix.diagonal_apply _ _ _
    simp only [he]
    split_ifs
    · exact h.proj c
    · exact Holo.zero

/-- The reduced matrix of the negative sign, before the scores. -/
theorem reduced : BlockHolo V fun z => (W z).minor.internal (Stack.fills (index A C) (W z).P) := by
  intro i j
  rcases j with l | b
  · exact h.minor_inv.mul h.minor_A i l
  · exact h.minor_inv.mul h.fills_holo i b

/-- Every entry of the negative row is holomorphic on `V`, including the columns of the
two fills. -/
theorem internal (i : Window.Rows A C) (j : Window.Cols A C) (x : X) (p : B.Leg) :
    DifferentiableOn ℂ (fun z => (W z).internal.A i j x p) V := by
  rcases V.eq_empty_or_nonempty with hV | ⟨z₀, hz₀⟩
  · rw [hV]
    exact differentiableOn_empty
  have hs : ∀ z ∈ V, (W z).scores = (W z₀).scores := fun z hz => by
    unfold Window.scores
    rw [h.floor z hz z₀ hz₀]
  have hb : Holo V fun z => block B (W z₀).scores
      ((W z).minor.internal (Stack.fills (index A C) (W z).P)) i j :=
    (h.reduced i j).mul (Holo.const _)
  refine (hb.congr fun z hz => ?_) x p
  simp only [internal_A, hs z hz]

end Regular

/-- One branch of the scored row on `V`: the negative row of the window data at each
point. -/
def family {g : ℕ} {V : Set (Trace.Space g)} (W : Trace.Space g → Window B t A C)
    (h : Regular W V) : Family B (Window.Rows A C) (Window.Cols A C) V where
  P z := (W z).internal
  regular := h.internal

end
end SectionConjecture.LogBound.InternalSheets
