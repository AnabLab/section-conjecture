import SectionConjecture.LogBound.Pivot.Branch

/-!
# Outputs on the simultaneous equation kernel

Lemma 22.2 (`lem:pivot`). Work pointwise in the register to compare
with the solution predicate for the presentations in [S].
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel.Pairing

variable {α : Type}

namespace Branch

variable {W : Type} [AddCommGroup W] [Module ℚ W] (A B : Branch α)

/-- The coefficient action on the ambient vector space of one register. -/
def applyRow {J : Type} [Fintype J] (c : J → ℚ) (x : J → W) : W := ∑ j, c j • x j

/-- Solve the internal equations and prescribe the output, for fixed leaf values. -/
def Sol (x : A.L → W) (z : W) : Prop :=
  (∀ i, applyRow (A.C i) x = 0) ∧ applyRow A.out x = z

/-- For the identity presentation the leaf value itself must be the output. -/
theorem sol_leaf (a : α) (s : ℝ) (x : Unit → W) (z : W) :
    (leaf a s).Sol x z ↔ x () = z := by
  have e : applyRow (fun _ : Unit => 1) x = x () := by
    rw [applyRow, Fintype.sum_unique, one_smul]
  exact ⟨fun h => e.symm.trans h.2, fun h => ⟨(fun i => nomatch i), e.trans h⟩⟩

private theorem both_zero (x : A.L ⊕ B.L → W) :
    (∀ i, applyRow (A.both B i) x = 0) ↔
      (∀ i, applyRow (A.C i) (x ∘ Sum.inl) = 0) ∧
      ∀ i, applyRow (B.C i) (x ∘ Sum.inr) = 0 := by
  rw [Sum.forall]
  simp [both, applyRow, Fintype.sum_sum_type]

private theorem split_row (x : A.L ⊕ B.L → W) (c : A.L → ℚ) (d : B.L → ℚ) :
    applyRow (Sum.elim c d) x = applyRow c (x ∘ Sum.inl) + applyRow d (x ∘ Sum.inr) := by
  rw [applyRow, Fintype.sum_sum_type]
  rfl

/-- On the simultaneous kernel a join gives precisely the sum of the outputs. -/
theorem sol_join (x : A.L ⊕ B.L → W) (z : W) :
    (A.join B).Sol x z ↔
      ∃ u v, A.Sol (x ∘ Sum.inl) u ∧ B.Sol (x ∘ Sum.inr) v ∧ u + v = z := by
  change ((∀ i, applyRow (A.both B i) x = 0) ∧ applyRow (Sum.elim A.out B.out) x = z) ↔ _
  rw [both_zero, split_row A B]
  constructor
  · rintro ⟨⟨ha, hb⟩, h⟩
    exact ⟨_, _, ⟨ha, rfl⟩, ⟨hb, rfl⟩, h⟩
  · rintro ⟨_, _, ⟨ha, rfl⟩, ⟨hb, rfl⟩, h⟩
    exact ⟨⟨ha, hb⟩, h⟩

/-- The extra equation of a meet enforces exactly the same output on both branches. -/
theorem sol_meet (x : A.L ⊕ B.L → W) (z : W) :
    (A.meet B).Sol x z ↔ A.Sol (x ∘ Sum.inl) z ∧ B.Sol (x ∘ Sum.inr) z := by
  unfold Sol
  change ((∀ i : Option (A.E ⊕ B.E), applyRow ((A.meet B).C i) x = 0) ∧
    applyRow (Sum.elim A.out 0) x = z) ↔ _
  rw [Option.forall]
  change ((applyRow (Sum.elim A.out (-B.out)) x = 0 ∧
    ∀ i, applyRow (A.both B i) x = 0) ∧ applyRow (Sum.elim A.out 0) x = z) ↔ _
  rw [both_zero, split_row A B, split_row A B]
  have hn : applyRow (-B.out) (x ∘ Sum.inr) = -applyRow B.out (x ∘ Sum.inr) := by
    simp [applyRow]
  have hz : applyRow (0 : B.L → ℚ) (x ∘ Sum.inr) = 0 := by simp [applyRow]
  rw [hn, hz, add_zero, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨⟨e, ha, hb⟩, h⟩
    exact ⟨⟨ha, h⟩, ⟨hb, e.symm.trans h⟩⟩
  · rintro ⟨⟨ha, h⟩, ⟨hb, k⟩⟩
    exact ⟨⟨h.trans k.symm, ha, hb⟩, h⟩

end Branch

end
end SectionConjecture.LogBound.Pivot
