import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.Index
import SectionConjecture.LogBound.Flags.Slots

/-!
# Restrictions of the label characters in Lemma 15.1

The difference of two characters belongs to the annihilator of S
exactly when the two characters agree on S. The annihilator of
an intersection is a sum, also for nonsplit extensions.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

variable {A : Type} [AddCommGroup A]

def ann (S : AddSubgroup A) : AddSubgroup (AddChar A ℂ) where
  carrier := {χ | ∀ a ∈ S, χ a = 1}
  zero_mem' _ _ := rfl
  add_mem' h k a ha := by rw [AddChar.add_apply, h a ha, k a ha, one_mul]
  neg_mem' h a ha := by rw [AddChar.neg_apply, h _ (S.neg_mem ha)]

theorem ann_anti : Antitone (ann (A := A)) :=
  fun _ _ h _ hx a ha => hx a (h ha)

theorem ann_top : ann (⊤ : AddSubgroup A) = ⊥ := by
  refine bot_unique fun χ h => AddSubgroup.mem_bot.mpr ?_
  exact AddChar.ext _ _ fun a => h a (AddSubgroup.mem_top _)

theorem ann_bot : ann (⊥ : AddSubgroup A) = ⊤ := by
  refine top_unique fun χ _ a ha => ?_
  rw [AddSubgroup.mem_bot.mp ha, AddChar.map_zero_eq_one]

theorem ann_sup (S T : AddSubgroup A) : ann (S ⊔ T) = ann S ⊓ ann T := by
  refine le_antisymm (le_inf (ann_anti le_sup_left) (ann_anti le_sup_right)) ?_
  intro χ h a ha
  obtain ⟨s,hs,t,ht,rfl⟩ := AddSubgroup.mem_sup.mp ha
  rw [AddChar.map_add_eq_mul, h.1 s hs, h.2 t ht, one_mul]

variable [Finite A]

/-- Lemma 15.1 (`lem:convolution`), the number of characters trivial
on S. Identify them with characters of A/S by quotient lift,
then use `AddChar.card_eq` and `AddSubgroup.index_mul_card`. -/
theorem card_ann (S : AddSubgroup A) :
    Nat.card (ann S) * Nat.card S = Nat.card A := by
  let f : AddChar (A ⧸ S) ℂ → ann S := fun χ =>
    ⟨χ.compAddMonoidHom (QuotientAddGroup.mk' S), by
      intro a ha
      change χ (a : A ⧸ S) = 1
      rw [(QuotientAddGroup.eq_zero_iff a).mpr ha, AddChar.map_zero_eq_one]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro χ ψ he
      exact AddChar.compAddMonoidHom_injective_left _
        (QuotientAddGroup.mk'_surjective S) (congrArg Subtype.val he)
    · rintro ⟨χ, hχ⟩
      have hk : S ≤ χ.toAddMonoidHom.ker := fun a ha => hχ a ha
      exact ⟨AddChar.toAddMonoidHomEquiv.symm
        (QuotientAddGroup.lift S χ.toAddMonoidHom hk), rfl⟩
  let := Fintype.ofFinite (A ⧸ S)
  have hcard : Nat.card (ann S) = S.index := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), AddSubgroup.index_eq_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  rw [hcard, AddSubgroup.index_mul_card]

/-- Lemma 15.1 (`lem:convolution`), cardinality identity for the
successive quotients. Use the second isomorphism theorem or
`AddSubgroup.relIndex_sup_right`. -/
theorem card_sum (S T : AddSubgroup A) :
    Nat.card (S ⊔ T : AddSubgroup A) * Nat.card (S ⊓ T : AddSubgroup A) =
    Nat.card S * Nat.card T := by
  have hs := AddSubgroup.relIndex_inf_mul_relIndex ⊥ S (S ⊔ T)
  have ht := AddSubgroup.relIndex_inf_mul_relIndex ⊥ S T
  rw [bot_inf_eq, inf_eq_left.mpr le_sup_left, AddSubgroup.relIndex_sup_left,
    AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at hs
  rw [bot_inf_eq, AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at ht
  rw [← hs, mul_assoc, mul_comm (S.relIndex T), ht]

/-- Lemma 15.1 (`lem:convolution`), in the dual label coordinates.
One inclusion follows by antitonicity. For equality use
`card_ann`, `card_sum` on both groups, and `ann_sup`. -/
theorem ann_inf (S T : AddSubgroup A) : ann (S ⊓ T) = ann S ⊔ ann T := by
  refine Eq.symm (AddSubgroup.eq_of_le_of_card_ge
    (sup_le (ann_anti inf_le_left) (ann_anti inf_le_right)) ?_)
  have h := congrArg₂ (· * ·) (card_sum (ann S) (ann T)) (card_sum S T)
  rw [← ann_sup, mul_comm (Nat.card ↥(S ⊔ T)) (Nat.card ↥(S ⊓ T)),
    mul_mul_mul_comm, card_ann, mul_mul_mul_comm (Nat.card (ann S)), card_ann, card_ann] at h
  have he := Nat.mul_right_cancel Nat.card_pos h
  exact (Nat.mul_right_cancel Nat.card_pos ((card_ann (S ⊓ T)).trans he.symm)).le

end
end SectionConjecture.LogBound.Flags
