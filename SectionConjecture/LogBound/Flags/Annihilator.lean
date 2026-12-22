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
  sorry

/-- Lemma 15.1 (`lem:convolution`), cardinality identity for the
successive quotients. Use the second isomorphism theorem or
`AddSubgroup.relIndex_sup_right`. -/
theorem card_sum (S T : AddSubgroup A) :
    Nat.card (S ⊔ T : AddSubgroup A) * Nat.card (S ⊓ T : AddSubgroup A) =
    Nat.card S * Nat.card T := by
  sorry

/-- Lemma 15.1 (`lem:convolution`), in the dual label coordinates.
One inclusion follows by antitonicity. For equality use
`card_ann`, `card_sum` on both groups, and `ann_sup`. -/
theorem ann_inf (S T : AddSubgroup A) : ann (S ⊓ T) = ann S ⊔ ann T := by
  sorry

end
end SectionConjecture.LogBound.Flags
