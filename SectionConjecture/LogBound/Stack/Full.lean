import SectionConjecture.LogBound.Stack.Condition
import SectionConjecture.LogBound.Stack.Labels

/-!
# Solving the full scored equations

Lemma 22.2 (`lem:pivot`). Identify the [S] solution predicate after
conditioning with the separate original variables and the fill variables.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

variable {I J Y X E O : Type} [Fintype X] [Fintype E] (e : E ⊕ O ≃ I)

variable [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype J] [Fintype Y]
  [Nonempty (J ⊕ Y)] (B : Bank X) (F : Pivot.Frame (Matrix X X ℂ) I J)
  (H G : (Matrix I I (Matrix X X ℂ))ˣ) (D : Matrix I Y (Matrix X X ℂ))
  (s : J ⊕ Y → ℂ) (hs : ∀ j, s j ≠ 0)

/-- Separate the operand contribution from the two independent fills.
The shear applies only to the first contribution. -/
def run (v : B.Port (J ⊕ Y) → ℂ) : I → X → ℂ :=
  act G.val (act H.val (act F.A (leaf B s v ∘ Sum.inl))) +
    act H.val (act D (leaf B s v ∘ Sum.inr))

/-- Reading the full scalar matrix gives the prescribed block values. -/
theorem run_eq (v : B.Port (J ⊕ Y) → ℂ) (i : I) (x : X) :
    ((raw B F H G D s hs).mat *ᵥ v) (i, x) = run B F H G D s v i x := by
  change (scored B s (F.stack H G D) *ᵥ v) (i, x) = _
  rw [read_scored, Pivot.Frame.stack, act_cols, act_mul, act_mul, act_mul]
  rfl

/-- The [S] solution predicate for the original stack fixes the
output blocks and sets only the internal equation blocks to zero. -/
theorem solves (v : B.Port (J ⊕ Y) → ℂ) (z : O × X → ℂ) :
    (outputs e (raw B F H G D s hs)).Sol v z ↔
      (∀ a, run B F H G D s v (e (.inl a)) = 0) ∧
      ∀ b, run B F H G D s v (e (.inr b)) = fun x => z (b, x) := by
  constructor
  · intro h
    constructor
    · intro a
      funext x
      rw [← run_eq B F H G D s hs]
      exact congrFun h (.inl (a, x))
    · intro b
      funext x
      rw [← run_eq B F H G D s hs]
      exact congrFun h (.inr (b, x))
  · rintro ⟨ha, hb⟩
    unfold PP.Sol
    funext k
    rcases k with ⟨a, x⟩ | ⟨b, x⟩
    · exact (run_eq B F H G D s hs v (e (.inl a)) x).trans (congrFun (ha a) x)
    · exact (run_eq B F H G D s hs v (e (.inr b)) x).trans (congrFun (hb b) x)

end
end SectionConjecture.LogBound.Stack
