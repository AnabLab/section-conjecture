import OAI.NumberTheory.Transcendence.VolumeComparison.Test
import SectionConjecture.LogBound.Pivot.Gates

/-!
# The full row (22.3) as a row test

Lemma 22.2 (`lem:pivot`) and (22.3) (`eq:actionmatrix`). The reduced
stacked matrix of a full row is a test of [S] §8 with identity pivot
columns: the blocks are matrices of Puiseux series on the ports of one
modem, the selected original columns are the pivots, and the scores are
restored on the original columns.

Both signs use the same frame, the same fills and the same scores. For
the negative sign (`G = 1`) the last gates drop out (`test_one_block`), as
stated after (22.3).
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation
open scoped Classical

variable {M : PortLayout} {Y : Finset ℝ} {I J Z L K : Type} [Field K]
  [Fintype I] [DecidableEq I]

/-- The ring of blocks: matrices of Puiseux series on the ports of the modem. -/
abbrev Block (M : PortLayout) (L K : Type) [Field K] : Type :=
  Matrix M.port M.port (Puiseux L K)

/-- The test of the reduced full row (22.3) with last gates `H` and shear `G`.
The rows are the stacked row blocks, the columns are the original columns
followed by the fills, the pivots are the selected original columns of the
frame. -/
def test (F : Pivot.Frame (Block M L K) I J) (H G : (Matrix I I (Block M L K))ˣ)
    (D : Matrix I Z (Block M L K)) (hY : Y.Nonempty) (score : J ⊕ Z → ℝ) :
    Test M Y I (J ⊕ Z) L K where
  nonempty := hY
  block := F.reduced H G D
  pivot := F.j.trans (Function.Embedding.inl)
  pivoted i j := by
    have h := F.pivot H G D i j
    simp only [Function.Embedding.trans_apply, Function.Embedding.inl_apply]
    convert h
  score := score

variable (F : Pivot.Frame (Block M L K) I J) (H G : (Matrix I I (Block M L K))ˣ)
  (D : Matrix I Z (Block M L K)) (hY : Y.Nonempty) (score : J ⊕ Z → ℝ)

@[simp] theorem test_block (i : I) (c : J ⊕ Z) :
    (test F H G D hY score).block i c = F.reduced H G D i c := rfl

@[simp] theorem test_score (c : J ⊕ Z) : (test F H G D hY score).score c = score c := rfl

@[simp] theorem test_pivot (j : I) : (test F H G D hY score).pivot j = .inl (F.j j) := rfl

/-- For the negative sign the reduced row is the internal row: it uses
neither the last gates nor the permutation `Q` (Lemma 22.2, last sentence). -/
theorem test_one_block (H' : (Matrix I I (Block M L K))ˣ) :
    (test F H 1 D hY score).block = (test F H' 1 D hY score).block := by
  funext i c
  exact (congrFun (congrFun (F.minus H D) i) c).trans
    (congrFun (congrFun (F.minus H' D) i) c).symm

end
end SectionConjecture.LogBound.FullRows
