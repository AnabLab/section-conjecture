import SectionConjecture.LogBound.Stack.Condition
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeComparison

/-!
# Cancel the finite-place correction of the two original stacks

Lemma 22.2 (`lem:pivot`), equation (22.2) `eq:tworows`.
The valued determinant correction and the total volume of the
equation rows agree for the two signs. Scores here may be
arbitrary nonzero scalars shared between the signs.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open scoped Classical

variable [HasFullValueGroup]

variable {I J Y X E O : Type} [Fintype X] [Fintype E] (e : E ⊕ O ≃ I) (B : Bank X)

/-- The full total minus the total of the conditioning equations. -/
theorem outputs_totalₚ [Fintype I] [Fintype O] (g : Gen (I × X)) (b : ValuedVolumeData) :
    (outputs e g).totalₚ b = g.totalₚ b - (equations e g).totalₚ b :=
  congrArg (· - (equations e g).totalₚ b) (g.total_reindexₚ b (order e X))

variable [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype J] [Fintype Y]
  (F : Pivot.Frame (Matrix X X ℂ) I J)
  (H G : (Matrix I I (Matrix X X ℂ))ˣ) (D : Matrix I Y (Matrix X X ℂ))
  (s : J ⊕ Y → ℂ) (hs : ∀ j, s j ≠ 0)
  [Nonempty (J ⊕ Y)]

/-- The correction in total volume for one sign. -/
theorem totalₚ (b : ValuedVolumeData) :
    (program B F H G D s hs).gen.totalₚ b = (raw B F H G D s hs).totalₚ b +
      b.t * Real.log (ν (compRingEquiv I X ℂ (F.change H G).val).det) := by
  rw [← push]
  exact Gen.total_pushₚ ..

/-- Exact cancellation of the volume correction at each cloud index,
before any limiting operation. -/
theorem differenceₚ (b : ValuedVolumeData) (i j : I) (h : i ≠ j) (z : Matrix X X ℂ) :
    (raw B F H (Pivot.shear i j h z) D s hs).totalₚ b - (raw B F H 1 D s hs).totalₚ b =
    (program B F H (Pivot.shear i j h z) D s hs).gen.totalₚ b -
      (program B F H 1 D s hs).gen.totalₚ b := by
  rw [totalₚ, totalₚ, Pivot.det_change, add_sub_add_right_eq_sub]

section

variable [Fintype O] (i j : I) (h : i ≠ j) (z : Matrix X X ℂ)

/-- Subtract the common equations, then cancel the volume correction. -/
theorem subtractₚ (hi : ∀ a, i ≠ e (.inl a)) (b : ValuedVolumeData) :
    (outputs e (raw B F H (Pivot.shear i j h z) D s hs)).totalₚ b -
      (outputs e (raw B F H 1 D s hs)).totalₚ b =
    (program B F H (Pivot.shear i j h z) D s hs).gen.totalₚ b -
      (program B F H 1 D s hs).gen.totalₚ b := by
  rw [outputs_totalₚ, outputs_totalₚ, same e B F H D s hs i j h z hi,
    sub_sub_sub_cancel_right, differenceₚ]

omit [HasFullValueGroup] in
private theorem cancel_dimₚ (a n q p : ℝ) (hq : q ≠ 0) :
    q * p * (a / (q * n)) = p * (a / n) := by
  rw [mul_comm q n, ← div_div, mul_comm q p, mul_assoc, mul_div_cancel₀ _ hq]

/-- The output register has `card O` blocks, the stacked register has
`card I`. For two outputs and `p` frequency windows this gives exactly
the factor in (22.2), at each index. -/
theorem factorₚ [Nonempty O] (hi : ∀ a, i ≠ e (.inl a)) (b : ValuedVolumeData) (p : ℝ) :
    (Fintype.card O : ℝ) * p *
      ((outputs e (raw B F H (Pivot.shear i j h z) D s hs)).volₚ b -
        (outputs e (raw B F H 1 D s hs)).volₚ b) =
    (Fintype.card I : ℝ) * p *
      ((program B F H (Pivot.shear i j h z) D s hs).gen.volₚ b -
        (program B F H 1 D s hs).gen.volₚ b) := by
  have : Nonempty I := ⟨i⟩
  have ho : (Fintype.card O : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hr : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [PP.volₚ, Gen.vol_eqₚ, ← sub_div, Fintype.card_prod, Nat.cast_mul]
  rw [cancel_dimₚ _ _ _ _ ho, cancel_dimₚ _ _ _ _ hr, subtractₚ e B F H D s hs i j h z hi]

end

end
end SectionConjecture.LogBound.Stack
