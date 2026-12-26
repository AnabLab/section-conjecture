import SectionConjecture.LogBound.OperandLetters.AtReceiver
import SectionConjecture.LogBound.FullRows.FrozenPerm
import SectionConjecture.LogBound.FullRows.EvaluatedPerm

/-!
# The unstruck gates on the ports of a marked instruction

Proof-TemplateProducts §§4–6, trmean 67–88. A digit permutation
acts before a moving gate. At reference leaves there is only the
permutation. The clipping atom is the identity.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

variable {L K : Type} [Fintype L] [Field K] [NumberField K]

/-- Units of the moving leaves, with preparations for all placed copies. -/
structure Placement (D : Design) (M : PortLayout) (L K : Type)
    [Fintype L] [Field K] [NumberField K] where
  motion : D.I → (Block M L K)ˣ
  prep : D.I ⊕ D.J → Slot D.q × List Bool → Equiv.Perm M.port

namespace Placement

variable {D : Design} {M : PortLayout} (u : Placement D M L K)

/-- Prepared point on a specific slot of the marked alphabet. -/
def point (i : Address D.I D.q) : (Block M L K)ˣ :=
  u.motion i.1 * glPerm (Puiseux L K) (u.prep (.inl i.1) i.2)

/-- Reference atoms have no moving factor. -/
def ref (j : Address D.J D.q) : Equiv.Perm M.port := u.prep (.inr j.1) j.2

/-- The gate family used by the marked row at either sign. -/
def gates : D.α → (Block M L K)ˣ := atomGate u.point (fun j => glPerm _ (u.ref j))

theorem clip : u.gates D.pair.o = 1 := rfl

/-- The stationary factor on a reference leaf is the identity. -/
def leaf : D.I ⊕ D.J → (Block M L K)ˣ := Sum.elim u.motion (fun _ => 1)

/-- Identify the actual atom in the row with the matrix product
on the ports, including the order of the two actions. -/
theorem placed (l : D.I ⊕ D.J) (r : Slot D.q × List Bool) :
    u.gates (letter (l, some r)) = u.leaf l * glPerm (Puiseux L K) (u.prep l r) := by
  cases l with
  | inl => rfl
  | inr j => exact (one_mul _).symm

variable {e : L → ℕ+} {s : GrowthBudget K e}

theorem carries_point (h : ∀ i, s.Carries (u.motion i)) (i : Address D.I D.q) :
    s.Carries (u.point i) := by
  have hh := (h i.1).mul ((0 : GrowthBudget K e).carries_glPerm (u.prep (.inl i.1) i.2))
  rw [GrowthBudget.merge_zero] at hh
  exact hh

/-- The cost is that of a single moving gate, independently of
the number of letters or the length of the shear word. -/
theorem carries (h : ∀ i, s.Carries (u.motion i)) : ∀ a, s.Carries (u.gates a)
  | .base => s.carries_one
  | .ref j => s.carries_glPerm (u.ref j)
  | .point i => u.carries_point h i

end Placement

end
end SectionConjecture.LogBound.OperandSheets
