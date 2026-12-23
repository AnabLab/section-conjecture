import SectionConjecture.LogBound.Stack.Rows
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic

/-!
# Cancellation on the actual scalar hub

Lemma 22.2 (`lem:pivot`), (22.2) and (22.3). The [S] determinant
rule applies to each original stack separately at every index.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

variable {I J Y X : Type} [Fintype X] (B : Bank X)

variable [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype J] [Fintype Y]
  (F : Pivot.Frame (Matrix X X ℂ) I J)
  (H G : (Matrix I I (Matrix X X ℂ))ˣ) (D : Matrix I Y (Matrix X X ℂ))
  (s : J ⊕ Y → ℂ) (hs : ∀ j, s j ≠ 0)

omit [Fintype J] in
/-- The change of rows is invertible on the entire scalar register. -/
theorem unit : IsUnit (compRingEquiv I X ℂ (F.change H G).val) :=
  (F.change H G).isUnit.map (compRingEquiv I X ℂ)

include hs in
/-- The original scored stack has full row rank because its reduction
has the original identity pivots. -/
theorem surj : Surj (scored B s (F.stack H G D)) := by
  intro v
  obtain ⟨u, h⟩ := (program B F H G D s hs).surj
    (compRingEquiv I X ℂ (F.change H G).val *ᵥ v)
  refine ⟨u, Matrix.mulVec_injective_of_isUnit (unit F H G) ?_⟩
  rw [mulVec_mulVec, reduce B F H G D s hs]
  exact h

variable [Nonempty (J ⊕ Y)]

/-- The original scored equations and both outputs, including the fills. -/
def raw (hs : ∀ j, s j ≠ 0) : Gen (I × X) :=
  ⟨B.layout (J ⊕ Y), scored B s (F.stack H G D), surj B F H G D s hs⟩

/-- Exactly the same port layout and the same scores are used on each side. -/
theorem push :
    (raw B F H G D s hs).push _ (Matrix.mulVec_surjective_iff_isUnit.mpr (unit F H G)) =
      (program B F H G D s hs).gen :=
  (Gen.mk.injEq ..).mpr ⟨rfl, heq_of_eq (reduce B F H G D s hs)⟩

/-- The correction in total volume for one sign. -/
theorem total (b : VolumeData) :
    (program B F H G D s hs).gen.total b = (raw B F H G D s hs).total b +
      b.t * Real.log ‖(compRingEquiv I X ℂ (F.change H G).val).det‖ := by
  rw [← push]
  exact Gen.total_push ..

/-- Exact cancellation of the volume correction at each cloud index,
before any limiting operation. -/
theorem difference (b : VolumeData) (i j : I) (h : i ≠ j) (z : Matrix X X ℂ) :
    (raw B F H (Pivot.shear i j h z) D s hs).total b - (raw B F H 1 D s hs).total b =
    (program B F H (Pivot.shear i j h z) D s hs).gen.total b -
      (program B F H 1 D s hs).gen.total b := by
  rw [total, total, Pivot.det_change, add_sub_add_right_eq_sub]

/-- The correction also cancels in the two normalized hub prices. -/
theorem normalized (b : VolumeData) (i j : I) (h : i ≠ j) (z : Matrix X X ℂ) :
    (raw B F H (Pivot.shear i j h z) D s hs).vol b - (raw B F H 1 D s hs).vol b =
    (program B F H (Pivot.shear i j h z) D s hs).gen.vol b -
      (program B F H 1 D s hs).gen.vol b := by
  simp only [Gen.vol_eq, ← sub_div, difference]

end
end SectionConjecture.LogBound.Stack
