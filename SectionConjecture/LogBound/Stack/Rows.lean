import SectionConjecture.LogBound.Scored.Program
import SectionConjecture.LogBound.Pivot.Shear

/-!
# The scored, reduced rows

Lemma 22.2 (`lem:pivot`), (22.3) (`eq:actionmatrix`). Lift the
block calculation to the actual labeled presentation used for Lemma 22.4.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

variable {I J Y X : Type} [Fintype X] (B : Bank X)

/-- Restore the indicated score on its original column and attach the
common wire product. -/
def block (s : J → ℂ) (A : Matrix I J (Matrix X X ℂ)) (i : I) (j : J) :
    Matrix X B.Leg ℂ := A i j * (s j • B.W.gen.mat)

/-- The full scalar matrix, with zero columns for unsynchronized labels. -/
def scored (s : J → ℂ) (A : Matrix I J (Matrix X X ℂ)) :
    Matrix (I × X) (B.Port J) ℂ := B.flat (block B s A)

/-- A change of the block rows multiplies the full scalar matrix on
the left. This works with scores already present. -/
theorem scored_mul [Fintype I] (s : J → ℂ) (G : Matrix I I (Matrix X X ℂ))
    (A : Matrix I J (Matrix X X ℂ)) :
    compRingEquiv I X ℂ G * scored B s A = scored B s (G * A) := by
  ext ⟨i, x⟩ p
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : p.2 = fun _ => p.2 B.anchor
  · have e (j : J) : (G * A) i j = ∑ k, G i k * A k j := Matrix.mul_apply
    simp only [scored, Bank.flat, Matrix.of_apply, ite_eq_left h, block, compRingEquiv_apply,
      comp_apply, e, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_assoc]
    simp only [Matrix.mul_apply]
  · simp [scored, Bank.flat, ite_eq_right h]

variable [Fintype I] [DecidableEq I] [DecidableEq X]
  (F : Pivot.Frame (Matrix X X ℂ) I J)
  (H G : (Matrix I I (Matrix X X ℂ))ˣ) (D : Matrix I Y (Matrix X X ℂ))
  (s : J ⊕ Y → ℂ)

/-- The designated columns are the same identity product with
the original scores, regardless of either last gate or the shear. -/
def program (hs : ∀ j, s j ≠ 0) : Program B I (J ⊕ Y) where
  A := block B s (F.reduced H G D)
  pivot := F.j.trans Function.Embedding.inl
  score i := s (.inl (F.j i))
  ne i := hs _
  diag i := by
    change block B s (F.reduced H G D) i (.inl (F.j i)) = _
    rw [block, F.pivot, ite_eq_left rfl, Matrix.one_mul]
  off i j h := by
    change block B s (F.reduced H G D) i (.inl (F.j j)) = _
    rw [block, F.pivot, ite_eq_right h, Matrix.zero_mul]

/-- In the negative program no last gate or permutation is used. -/
theorem negative (hs : ∀ j, s j ≠ 0) :
    (program B F H 1 D s hs).A = block B s (F.internal D) := by
  change block B s (F.reduced H 1 D) = _
  rw [F.minus]

/-- The change from the original scored stack to the program. -/
theorem reduce (hs : ∀ j, s j ≠ 0) :
    compRingEquiv I X ℂ (F.change H G).val * scored B s (F.stack H G D) =
      B.flat (program B F H G D s hs).A := by
  rw [scored_mul, F.transform]
  rfl

end
end SectionConjecture.LogBound.Stack
