import SectionConjecture.LogBound.Stack.Action
import SectionConjecture.LogBound.Pivot.Minor
import SectionConjecture.LogBound.Pivot.Gates
import SectionConjecture.LogBound.Pivot.Display

/-!
# The two independent rational systems inside the stack

Lemma 22.2 (`lem:pivot`). Identify the gated matrix with the two
original equation systems on their respective variables.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

open Pivot

variable {α X : Type} (A B : Branch α)

/-- Order the two lists of equations, then the two outputs.
False indexes the first operand. -/
def index : (A.E ⊕ B.E) ⊕ Bool ≃ Option A.E ⊕ Option B.E :=
  (Equiv.sumCongr (Equiv.refl _) Equiv.boolEquivPUnitSumPUnit.{0, 0}).trans
    ((Equiv.sumSumSumComm ..).trans
      (Equiv.sumCongr (Equiv.optionEquivSumPUnit _).symm (Equiv.optionEquivSumPUnit _).symm))

/-- Values of the full list of rational rows on the assigned variables. -/
def report (v : A.L ⊕ B.L → X → ℂ) (i : Option A.E ⊕ Option B.E) : X → ℂ :=
  Branch.applyRow ((A.operands B).A i) v

variable (v : A.L ⊕ B.L → X → ℂ)

/-- The first operand uses exactly its own ports in the full list. -/
theorem report_left (i : Option A.E) :
    report A B v (.inl i) = Branch.applyRow (A.packed i) (v ∘ Sum.inl) := by
  simp [report, Branch.operands_matrix, Branch.applyRow, Fintype.sum_sum_type]

/-- The second operand uses exactly its own ports in the full list. -/
theorem report_right (i : Option B.E) :
    report A B v (.inr i) = Branch.applyRow (B.packed i) (v ∘ Sum.inr) := by
  simp [report, Branch.operands_matrix, Branch.applyRow, Fintype.sum_sum_type]

/-- The two solution predicates on disjoint leaves are equivalent to
zero internal rows with the assigned values on the two output rows. -/
theorem report_sol (x y : X → ℂ) :
    A.Sol (v ∘ Sum.inl) x ∧ B.Sol (v ∘ Sum.inr) y ↔
      (∀ a, report A B v (index A B (.inl a)) = 0) ∧
      report A B v (index A B (.inr false)) = x ∧
      report A B v (index A B (.inr true)) = y := by
  rw [Sum.forall]
  change _ ↔ ((∀ a, report A B v (.inl (some a)) = 0) ∧
    (∀ b, report A B v (.inr (some b)) = 0)) ∧ report A B v (.inl none) = x ∧
    report A B v (.inr none) = y
  simp only [report_left, report_right]
  exact and_and_and_comm

variable [Fintype X] [DecidableEq X]

/-- The scalar matrix embedded into the block ring, before final gates. -/
def embedded (V : A.L ⊕ B.L → (Matrix X X ℂ)ˣ) :
    Pivot.Frame (Matrix X X ℂ) (Option A.E ⊕ Option B.E) (A.L ⊕ B.L) :=
  ((A.operands B).map (Rat.castHom ℂ)).gated V

/-- The genuine gated block matrix is the rational presentation on
the variables after applying their individual gates. -/
theorem act_embedded (V : A.L ⊕ B.L → (Matrix X X ℂ)ˣ) :
    act (embedded A B V).A v = report A B (fun j => (V j).val *ᵥ v j) := by
  funext i
  unfold act report Branch.applyRow
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((A.operands B).A i j : ℂ) • (V j).val) *ᵥ v j =
    (A.operands B).A i j • ((V j).val *ᵥ v j)
  rw [smul_mulVec, Rat.cast_smul_eq_qsmul]

end
end SectionConjecture.LogBound.Stack
