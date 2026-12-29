import SectionConjecture.LogBound.LeafTemplates.Plan

/-!
# A zero-width digit for the unused moving coordinates

Proof-TemplateProducts §4. Reserve one digit at the beginning of every
moving leaf for its origin factors. The digit counts are fixed before
choosing any board. The reference tree retains its own digit lists.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open LeafPlacement LeafTemplates

/-- Include a leading origin in the moving digit charts. Even when that
origin has dimension one, the same digit position is reserved. -/
def padMoving (d : OperandLetters.Design) : OperandLetters.Design :=
  { d with
    g := Sum.elim (fun l => d.g (.inl l) + 1) (fun l => d.g (.inr l))
    θ := by
      rintro (l | l)
      · exact Fin.cons 0 (d.θ (.inl l))
      · exact d.θ (.inr l)
    half := by
      rintro (l | l) j
      · cases j using Fin.cases with
        | zero => exact show (0 : ℝ) ≤ 1 / 2 by norm_num
        | succ j => exact d.half (.inl l) j
      · exact d.half (.inr l) j }

/-- Both geodesic trees remain unchanged. -/
theorem padMoving_tree (d : OperandLetters.Design) (e : Bool) :
    (padMoving d).E e = d.E e := by
  cases e <;> rfl

theorem padMoving_reference (d : OperandLetters.Design) (l : d.J) :
    (padMoving d).θ (.inr l) = d.θ (.inr l) := rfl

theorem padMoving_point (d : OperandLetters.Design) (l : d.I) :
    (padMoving d).θ (.inl l) = Fin.cons 0 (d.θ (.inl l)) := rfl

variable {R : Type} {k τ C ζ : ℝ} {m : Menu} {r : R → List ℝ}
    (h : Fits (Sum.elim (sites k m) r) τ)
    (E : SignalTerms.Tree R) (n : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

theorem padMoving_left :
    (padMoving (design h E n hc K hz)).E false = left (LeafPlacement.layout m) R := rfl

/-- The raw temperatures are the origin followed by exactly the menu sites. -/
theorem padMoving_raw (l : Slot (LeafPlacement.layout m)) (j : Fin ((sites k m l).length + 1)) :
    ((padMoving (design h E n hc K hz)).θ (.inl l) j : ℝ) * τ =
      Fin.cons (α := fun _ => ℝ) 0 (sites k m l).get j := by
  cases j using Fin.cases with
  | zero => exact zero_mul τ
  | succ j => exact h.raw (.inl l) j

end
end SectionConjecture.LogBound.LeafLinks
