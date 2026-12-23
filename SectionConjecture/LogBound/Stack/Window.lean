import SectionConjecture.LogBound.Stack.Full
import SectionConjecture.LogBound.Stack.FinalGates
import SectionConjecture.LogBound.Stack.Scalar

/-!
# The two window programs on scored leaves

Lemma 22.2 (`lem:pivot`), the two signs of (22.3) with the same
rational minor, inverse and placements.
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

/-- The §22 data shared by the two signs. The last gates and the shear
are supplied separately. The two baseline columns have their own scores. -/
structure Window (B : Bank X) (t : ℝ) (A C : Branch α) where
  V : α → (Matrix X X ℂ)ˣ
  P : Bool → Matrix X X ℂ
  floor : Bool → ℝ

namespace Window

/-- Equation and output blocks. -/
abbrev Rows (A C : Branch α) := Option A.E ⊕ Option C.E

/-- Separate occurrences of every leaf and the two extra columns. -/
abbrev Cols (A C : Branch α) := (A.L ⊕ C.L) ⊕ Bool

variable (T : Window B t A C)

/-- The original atom generators in the cloud model. -/
def sources : Sources α X B.W.gen.portLayout where
  mat a := (T.V a).val * B.W.gen.mat
  surj a := Surj.mul (Matrix.mulVec_surjective_iff_isUnit.mpr (T.V a).isUnit) B.W.gen.surj

/-- The occurrence map to the shifted atoms in the two terms. -/
def labels (A C : Branch α) : A.L ⊕ C.L → α × ℝ := Sum.elim A.label C.label

/-- Leaf gates, counting repeated occurrences separately. -/
def gates : A.L ⊕ C.L → (Matrix X X ℂ)ˣ := fun j => T.V (labels A C j).1

/-- Common scalar pivot, specialized to these gates. -/
def minor : Pivot.Frame (Matrix X X ℂ) (Rows A C) (A.L ⊕ C.L) := embedded A C T.gates

/-- The [S] complex scores of the original leaves and of both fills. -/
def scores (j : Cols A C) : ℂ :=
  (Real.exp (Sum.elim (fun k => (labels A C k).2) T.floor j / t) : ℂ)

/-- Every selected score is nonzero. -/
theorem scores_ne (j : Cols A C) : T.scores j ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

variable (L : Bool → (Matrix X X ℂ)ˣ) (Z : Matrix X X ℂ)

/-- The two actual output registers, after conditioning the original rows. -/
def full : PP (Bool × X) :=
  let e := index A C
  outputs e (raw B T.minor (last e L) (mix e Z) (fills e T.P) T.scores T.scores_ne)

/-- The scored row tensor for the hub calculation. -/
def tensor : Program B (Rows A C) (Cols A C) :=
  let e := index A C
  program B T.minor (last e L) (mix e Z) (fills e T.P) T.scores T.scores_ne

/-- In particular the negative tensor, including its scores, uses
neither the last gates nor a permutation of the outputs. -/
def internal : Program B (Rows A C) (Cols A C) :=
  program B T.minor 1 1 (fills (index A C) T.P) T.scores T.scores_ne

/-- The presentation of the negative tensor itself is independent of L. -/
theorem minus : T.tensor L 0 = T.internal := by
  unfold tensor internal
  dsimp only
  rw [mix_zero]
  have he := negative B T.minor (last (index A C) L) (fills (index A C) T.P)
    T.scores T.scores_ne
  have he' := negative B T.minor 1 (fills (index A C) T.P) T.scores T.scores_ne
  exact (Program.mk.injEq ..).mpr ⟨he.trans he'.symm, rfl, rfl⟩

/-- The same factor multiplies the difference of reduced prices for
both signs, with one fixed presentation of the negative price. -/
theorem price (b : VolumeData) (p : ℝ) :
    2 * p * ((T.full L Z).vol b - (T.full L 0).vol b) =
      (Fintype.card (Rows A C) : ℝ) * p *
        ((T.tensor L Z).gen.vol b - T.internal.gen.vol b) := by
  let e := index A C
  have hi (a : A.E ⊕ C.E) : e (.inr false) ≠ e (.inl a) := e.injective.ne (by simp)
  have h := factor e B T.minor (last e L) (fills e T.P) T.scores T.scores_ne
    _ _ (distinct e) Z hi b p
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← T.minus L]
  unfold full tensor
  dsimp only
  rw [mix_zero]
  exact h

end Window

end
end SectionConjecture.LogBound.Stack
