import Mathlib.Data.Set.Card

/-!
# A fixed number of slots for a varying finite set

Section 23.8. Several readings can refer to the same price.
The bound here counts distinct numerical tests, even for an empty list.
-/

namespace SectionConjecture.LogBound.MarkedCatalogue

noncomputable section

variable {X : Type*} {N : ℕ}

/-- A finite set of entries in a fixed allowance of slots. -/
structure Portion (X : Type*) (N : ℕ) where
  entries : Set X
  finite : entries.Finite
  bound : entries.ncard ≤ N

namespace Portion

variable (T : Portion X N) (o : X)

/-- One presentation fixed before looking at a sampled point. -/
def position : T.entries ↪ Fin N := by
  letI := T.finite.fintype
  exact (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact T.bound)).some

/-- Unused positions take a designated zero-cost value. -/
def fill : Fin N → X := Function.extend T.position Subtype.val (fun _ => o)

/-- The original entry occurs on the list, with no change of value. -/
theorem present {x : X} (hx : x ∈ T.entries) : ∃ i, T.fill o i = x :=
  ⟨T.position ⟨x, hx⟩, T.position.injective.extend_apply _ _ _⟩

/-- No additional mathematical tests arise from padding. -/
theorem cases (i : Fin N) : T.fill o i ∈ T.entries ∨ T.fill o i = o := by
  by_cases h : ∃ x, T.position x = i
  · obtain ⟨x, rfl⟩ := h
    left
    rw [fill, T.position.injective.extend_apply]
    exact x.property
  · exact Or.inr (Function.extend_apply' _ _ _ h)


/-- A computed list of bounded length is always enough.
Duplicates can be dropped without a change of price. -/
def ofFamily {I : Type*} [Finite I] (f : I → X) (hn : Nat.card I ≤ N) : Portion X N where
  entries := Set.range f
  finite := by rw [← Set.image_univ]; exact Set.finite_univ.image f
  bound := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (s := Set.univ) (f := f)).trans (by simpa using hn)

end Portion

end
end SectionConjecture.LogBound.MarkedCatalogue
