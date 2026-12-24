import SectionConjecture.LogBound.RaySizes.Digits

/-!
# The size of each tap is the order of the subgroup

Lemmas 15.1 and 21.4. At each level, quotient the character
group by the annihilator. Thus a count on the two rows of any
adapted chart equals a count on the original group.
-/

namespace SectionConjecture.LogBound.RaySizes

noncomputable section
open Flags
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} {D : Chain A}
    {c : Chart A n} {p q : Profile}

/-- Identify the whole coordinate product with the cosets of the
annihilator, using any system of representatives of the two rows. -/
theorem quotient (h : c.Reads D p) (i : ℕ) :
    Nonempty (Digits c p i ≃ (AddChar A ℂ ⧸ ann (D i))) := by
  obtain ⟨f, hf⟩ := (onto c p i).hasRightInverse
  let r : Digits c p i → AddChar A ℂ ⧸ ann (D i) := fun z => ↑(f z)
  have hr (z : Digits c p i) (x : AddChar A ℂ) :
      r z = ↑x ↔ z = digits c p i x := by
    change (↑(f z) : AddChar A ℂ ⧸ ann (D i)) = ↑x ↔ _
    rw [QuotientAddGroup.eq_iff_sub_mem, ← fibres h, hf z]
  refine ⟨Equiv.ofBijective r ⟨fun u v huv => ?_, ?_⟩⟩
  · exact ((hr u (f v)).mp huv).trans (hf v)
  · intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (ann (D i)) z
    exact ⟨digits c p i x, (hr _ x).mpr rfl⟩

variable [Finite A]

/-- The dual restriction can be used even when no homomorphic
splitting of the flag exists. -/
theorem size (h : c.Reads D p) (i : ℕ) : Nat.card (Digits c p i) = Nat.card (D i) := by
  let := Fintype.ofFinite A
  obtain ⟨e⟩ := quotient h i
  have hx : Nat.card (AddChar A ℂ) = Nat.card A := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  rw [Nat.card_congr e, ← AddSubgroup.index_eq_card]
  apply Nat.mul_right_cancel (Nat.card_pos (α := ann (D i)))
  rw [AddSubgroup.index_mul_card, hx, mul_comm, card_ann]

/-- The product of the alphabet sizes at one tap. -/
theorem product (h : c.Reads D p) (i : ℕ) :
    (∏ j ∈ Finset.range n,
      Nat.card (Set.range (above (c.u j) (p.u j) i)) *
      Nat.card (Set.range (above (c.v j) (p.v j) i))) = Nat.card (D i) := by
  rw [← size h i, Nat.card_pi]
  simp_rw [Nat.card_prod]
  exact (Fin.prod_univ_eq_prod_range _ _).symm

end
end SectionConjecture.LogBound.RaySizes
