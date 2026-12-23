import SectionConjecture.LogBound.Pivot.Branch

/-!
# The two scalar minors on the original variables

Lemma 22.2 (`lem:pivot`). Use the disjoint sum of the two lists of rows,
so the outputs have fixed indices even when one input has no equations.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel.Pairing

variable {α : Type}

namespace Frame

variable {K I J U V : Type} [Ring K]
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

/-- A block diagonal minor for two lists of disjoint variables. -/
def pair (F : Frame K I J) (T : Frame K U V) : Frame K (I ⊕ U) (J ⊕ V) where
  A := fromBlocks F.A 0 0 T.A
  j := F.j.sumMap T.j
  Q :=
    { val := fromBlocks F.Q.val 0 0 T.Q.val
      inv := fromBlocks F.Q.inv 0 0 T.Q.inv
      val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
      inv_val := by simp [fromBlocks_multiply, fromBlocks_one] }
  selected := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact Matrix.ext_iff.mpr F.selected i j
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j => exact Matrix.ext_iff.mpr T.selected i j

end Frame

namespace Branch

variable (A B : Branch α)

/-- The output is indexed by `none`, independently of the number of equations. -/
def packed : Matrix (Option A.E) A.L ℚ := of fun i => i.elim A.out A.C

/-- Prescribe the entire list, including the output row. -/
theorem surj : Function.Surjective A.packed.mulVec := by
  intro v
  obtain ⟨x, hx, ex⟩ := A.prescribe (v ∘ some) (v none)
  refine ⟨x, ?_⟩
  funext i
  cases i with
  | none => exact ex
  | some i => exact congrFun hx i

/-- Choose once for one operand using its rational matrix. -/
def pick : Frame ℚ (Option A.E) A.L := (Frame.select A.packed A.surj).choose

/-- Selection has kept every entry of the original presentation. -/
theorem pick_matrix : A.pick.A = A.packed := (Frame.select A.packed A.surj).choose_spec

/-- Combine the two separately selected pivot sets. -/
def operands : Frame ℚ (Option A.E ⊕ Option B.E) (A.L ⊕ B.L) := A.pick.pair B.pick

/-- The two lists of equations and outputs before gating. -/
theorem operands_matrix : (A.operands B).A = fromBlocks A.packed 0 0 B.packed := by
  change fromBlocks A.pick.A 0 0 B.pick.A = _
  rw [pick_matrix, pick_matrix]

/-- The number of variables equals the term size even with repeated atoms. -/
theorem card_leaves (u : Term α) : Fintype.card (compile u).L = u.size := by
  induction u with
  | leaf => exact Fintype.card_unit
  | sup u v hu hv | inf u v hu hv =>
    exact (Fintype.card_sum.trans (congrArg₂ (· + ·) hu hv))

/-- Bound the number of stacked blocks by the two term sizes. -/
theorem row_bound (u v : Term α) :
    Fintype.card (Option (compile u).E ⊕ Option (compile v).E) ≤ u.size + v.size := by
  have h := Fintype.card_le_of_embedding ((compile u).operands (compile v)).j
  rwa [Fintype.card_sum (α := (compile u).L), card_leaves, card_leaves] at h

end Branch

end
end SectionConjecture.LogBound.Pivot
