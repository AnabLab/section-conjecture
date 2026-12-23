import SectionConjecture.LogBound.Stack.Volume
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice

/-!
# The common equations in the two full terms

Lemma 22.2 (`lem:pivot`), final volume subtraction. Condition the
original matrices before reducing their rows.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

variable {I J Y X E O : Type} [Fintype X] [Fintype E] (e : E ⊕ O ≃ I)

/-- Put the equation blocks first and the output blocks last. -/
def order (X : Type) : E × X ⊕ O × X ≃ I × X :=
  (Equiv.sumProdDistrib E O X).symm.trans (e.prodCongr (Equiv.refl X))

/-- Impose the first list of equations, leaving the original outputs. -/
def outputs (g : Gen (I × X)) : PP (O × X) :=
  ⟨E × X, g.rows _ (order e X).injective⟩

/-- The common list of conditioned blocks. -/
def equations (g : Gen (I × X)) : Gen (E × X) := (outputs e g).cond

/-- The full total minus the total of the conditioning equations. -/
theorem outputs_total [Fintype I] [Fintype O] (g : Gen (I × X)) (b : VolumeData) :
    (outputs e g).total b = g.total b - (equations e g).total b :=
  congrArg (· - (equations e g).total b) (g.total_reindex b (order e X))

private theorem outputs_cond_eq (M : PortLayout) (U V : Matrix (I × X) M.port ℂ)
    (hU : Surj U) (hV : Surj V)
    (h : ∀ a x p, U (e (.inl a), x) p = V (e (.inl a), x) p) :
    equations e ⟨M, U, hU⟩ = equations e ⟨M, V, hV⟩ := by
  refine (Gen.mk.injEq ..).mpr ⟨rfl, heq_of_eq (Matrix.ext ?_)⟩
  exact fun ⟨a, x⟩ p => h a x p

section
variable {R : Type} [Ring R] [Fintype I] [DecidableEq I]

/-- The only row affected by the shear is its target. Fills are
placed after the shear and are unchanged even on that row. -/
theorem stack_eq (F : Pivot.Frame R I J) (H : (Matrix I I R)ˣ)
    (D : Matrix I Y R) (i j : I) (h : i ≠ j) (z : R) {k : I} (hk : i ≠ k) (l : J ⊕ Y) :
    F.stack H (Pivot.shear i j h z) D k l = F.stack H 1 D k l := by
  cases l with
  | inr => rfl
  | inl a =>
    change (((1 : Matrix I I R) + single i j z) * (H.val * F.A)) k a =
      ((1 : Matrix I I R) * (H.val * F.A)) k a
    rw [Matrix.add_mul, Matrix.add_apply, add_eq_left]
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun u _ => by rw [single_apply_of_row_ne hk, zero_mul]

end

variable [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype J] [Fintype Y]
  [Nonempty (J ⊕ Y)] (B : Bank X) (F : Pivot.Frame (Matrix X X ℂ) I J)
  (H : (Matrix I I (Matrix X X ℂ))ˣ) (D : Matrix I Y (Matrix X X ℂ))
  (s : J ⊕ Y → ℂ) (hs : ∀ j, s j ≠ 0)
  (i j : I) (h : i ≠ j) (z : Matrix X X ℂ)

/-- Even as full presentations with all the flags, the equation rows
coincide for both signs when the shear targets an output. -/
theorem same (hi : ∀ a, i ≠ e (.inl a)) :
    equations e (raw B F H (Pivot.shear i j h z) D s hs) =
      equations e (raw B F H 1 D s hs) := by
  refine outputs_cond_eq e (B.layout (J ⊕ Y))
    (scored B s (F.stack H (Pivot.shear i j h z) D)) (scored B s (F.stack H 1 D))
    (surj B F H _ D s hs) (surj B F H _ D s hs) ?_
  intro a x p
  change B.Port (J ⊕ Y) at p
  simp only [scored, Bank.flat, Matrix.of_apply, block, stack_eq F H D i j h z (hi a)]

variable [Fintype O]

/-- Subtract the common equations, then cancel the volume correction. -/
theorem subtract (hi : ∀ a, i ≠ e (.inl a)) (b : VolumeData) :
    (outputs e (raw B F H (Pivot.shear i j h z) D s hs)).total b -
      (outputs e (raw B F H 1 D s hs)).total b =
    (program B F H (Pivot.shear i j h z) D s hs).gen.total b -
      (program B F H 1 D s hs).gen.total b := by
  rw [outputs_total, outputs_total, same e B F H D s hs i j h z hi,
    sub_sub_sub_cancel_right, difference]

private theorem cancel_dim (a n q p : ℝ) (hq : q ≠ 0) :
    q * p * (a / (q * n)) = p * (a / n) := by
  rw [mul_comm q n, ← div_div, mul_comm q p, mul_assoc, mul_div_cancel₀ _ hq]

/-- The output register has `card O` blocks, the stacked register has
`card I`. For two outputs and p frequency windows this gives exactly
the factor in (22.2), at each index. -/
theorem factor [Nonempty O] (hi : ∀ a, i ≠ e (.inl a)) (b : VolumeData) (p : ℝ) :
    (Fintype.card O : ℝ) * p *
      ((outputs e (raw B F H (Pivot.shear i j h z) D s hs)).vol b -
        (outputs e (raw B F H 1 D s hs)).vol b) =
    (Fintype.card I : ℝ) * p *
      ((program B F H (Pivot.shear i j h z) D s hs).gen.vol b -
        (program B F H 1 D s hs).gen.vol b) := by
  have : Nonempty I := ⟨i⟩
  have ho : (Fintype.card O : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hr : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [PP.vol, Gen.vol_eq, ← sub_div, Fintype.card_prod, Nat.cast_mul]
  rw [cancel_dim _ _ _ _ ho, cancel_dim _ _ _ _ hr, subtract e B F H D s hs i j h z hi]

end
end SectionConjecture.LogBound.Stack
