import SectionConjecture.LogBound.FullRows.Scalar

/-!
# A uniform finite list of rational pivot entries

Lemma 22.2 and trchoice §23.1, item 4. The scalar minor is
selected from the rational matrix of the expression. Forgetting
the labels and shifts keeps that matrix and also keeps its chosen
pivot. At bounded column count only finitely many trees occur.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel.Pairing Pivot

namespace Pivot.Branch

variable {α : Type}

/-- Retain exactly the equations and output row used to select the minor. -/
def unlabeled (B : Branch α) : Branch Unit :=
  { B with label := fun _ => ((), 0) }

theorem unlabeled_join (A B : Branch α) :
    (A.join B).unlabeled = A.unlabeled.join B.unlabeled := by
  have h : (fun _ : A.L ⊕ B.L => (((), 0) : Unit × ℝ)) =
      Sum.elim A.unlabeled.label B.unlabeled.label := by
    funext i
    cases i <;> rfl
  exact congrArg (fun l => { (A.join B).unlabeled with label := l }) h

theorem unlabeled_meet (A B : Branch α) :
    (A.meet B).unlabeled = A.unlabeled.meet B.unlabeled := by
  have h : (fun _ : A.L ⊕ B.L => (((), 0) : Unit × ℝ)) =
      Sum.elim A.unlabeled.label B.unlabeled.label := by
    funext i
    cases i <;> rfl
  exact congrArg (fun l => { (A.meet B).unlabeled with label := l }) h

/-- The expression with every leaf labelled by the same zero shift. -/
def form : Term α → Term Unit
  | .leaf _ _ => .leaf () 0
  | .sup u v => .sup (form u) (form v)
  | .inf u v => .inf (form u) (form v)

theorem compile_form (u : Term α) : compile (form u) = (compile u).unlabeled := by
  induction u with
  | leaf => rfl
  | sup u v hu hv => rw [form, compile, compile, hu, hv, unlabeled_join]
  | inf u v hu hv => rw [form, compile, compile, hu, hv, unlabeled_meet]

private def forms : ℕ → Set (Term Unit)
  | 0 => ∅
  | n + 1 => insert (.leaf () 0)
      (Set.image2 Term.sup (forms n) (forms n) ∪ Set.image2 Term.inf (forms n) (forms n))

private theorem forms_finite (n : ℕ) : (forms n).Finite := by
  induction n with
  | zero => exact Set.finite_empty
  | succ n ih => exact ((ih.image2 _ ih).union (ih.image2 _ ih)).insert _

private theorem form_mem {n : ℕ} (u : Term α) (hu : u.size ≤ n) : form u ∈ forms n := by
  induction n generalizing u with
  | zero => exact False.elim (u.size_pos.not_ge hu)
  | succ n ih =>
    cases u with
    | leaf => exact Set.mem_insert _ _
    | sup u v =>
      have := u.size_pos
      have := v.size_pos
      simp only [Term.size] at hu
      exact Set.mem_insert_of_mem _ (Or.inl
        (Set.mem_image2_of_mem (ih u (by omega)) (ih v (by omega))))
    | inf u v =>
      have := u.size_pos
      have := v.size_pos
      simp only [Term.size] at hu
      exact Set.mem_insert_of_mem _ (Or.inr
        (Set.mem_image2_of_mem (ih u (by omega)) (ih v (by omega))))

end Pivot.Branch

namespace FullRows

variable {α : Type}

/-- Both parts of the coefficient list, including the inverse of the
selected pivot minor, are unchanged by erasing the leaf data. -/
theorem ratEntries_form (u v : Term α) :
    ratEntries (Branch.form u) (Branch.form v) = ratEntries u v := by
  unfold ratEntries
  rw [Branch.compile_form, Branch.compile_form]
  rfl

/-- A bound on the number of columns suffices even with arbitrary
types of ports, arbitrary real shifts and an unbounded number of labels. -/
theorem uniform_ratEntries (n : ℕ) :
    ∃ Q : Finset ℚ, ∀ {α : Type} (u v : Term α),
      Fintype.card (Cols u v) ≤ n → ratEntries u v ⊆ Q := by
  let R := ⋃ u ∈ Branch.forms n, ⋃ v ∈ Branch.forms n, ratEntries u v
  have hR : R.Finite := (Branch.forms_finite n).biUnion fun u _ =>
    (Branch.forms_finite n).biUnion fun v _ => ratEntries_finite u v
  refine ⟨hR.toFinset, fun {α} u v huv => ?_⟩
  simp only [Cols, Fintype.card_sum, Branch.card_leaves] at huv
  rw [← ratEntries_form u v]
  intro x hx
  exact hR.mem_toFinset.mpr (Set.mem_biUnion (Branch.form_mem u (by omega))
    (Set.mem_biUnion (Branch.form_mem v (by omega)) hx))

end FullRows
end
end SectionConjecture.LogBound
