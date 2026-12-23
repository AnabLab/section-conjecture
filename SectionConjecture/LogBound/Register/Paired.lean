import SectionConjecture.LogBound.Ranks.Pair

/-!
# Both real copies of a complex restriction

Sections 14–16. The presentation uses one list of polynomial
coefficients. The wire of a complex coordinate uses two identical
copies of that list. To keep the `Interval` projection on one list,
we pull the length back along the product X ↦ X × X. We account
for the square of the index separately.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Register

open Ranks

noncomputable section

variable {A : ℕ → Type} [∀ j, AddCommGroup (A j)]
variable {X Y : Restrictions A}

/-- Each of the two real copies satisfies the same subgroup condition. -/
def paired (X : Restrictions A) : Restrictions (fun j => A j × A j) :=
  fun j => (X j).prod (X j)

theorem paired_mono (h : X ≤ Y) : paired X ≤ paired Y :=
  fun j => AddSubgroup.prod_mono (h j) (h j)

theorem paired_inf (X Y : Restrictions A) : paired (X ⊓ Y) = paired X ⊓ paired Y := by
  funext j
  exact le_antisymm (le_inf (paired_mono inf_le_left j) (paired_mono inf_le_right j))
    (fun _ h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩)

theorem paired_sup (X Y : Restrictions A) : paired (X ⊔ Y) = paired X ⊔ paired Y := by
  refine le_antisymm ?_ (sup_le (paired_mono le_sup_left) (paired_mono le_sup_right))
  intro j z h
  obtain ⟨x, hx, y, hy, e⟩ := AddSubgroup.mem_sup.mp (show z.1 ∈ X j ⊔ Y j from h.1)
  obtain ⟨w, hw, t, ht, d⟩ := AddSubgroup.mem_sup.mp (show z.2 ∈ X j ⊔ Y j from h.2)
  exact AddSubgroup.mem_sup.mpr ⟨(x, w), ⟨hx, hw⟩, (y, t), ⟨hy, ht⟩, Prod.ext e d⟩

theorem paired_length {m : Restrictions (fun j => A j × A j) → ℝ} (h : Length m) :
    Length (m ∘ paired (A := A)) where
  mono := fun _ _ hxy => h.mono (paired_mono hxy)
  supermod X Y := by
    simp only [Function.comp_apply, paired_inf, paired_sup]
    exact h.supermod _ _

private theorem card_pair {B : Type} [AddCommGroup B] (T : AddSubgroup B) :
    Nat.card (T.prod T) = Nat.card T ^ 2 := by
  rw [Nat.card_congr (AddSubgroup.prodEquiv T T).toEquiv, Nat.card_prod, sq]

theorem paired_index [∀ j, Finite (A j)] (h : X ≤ Y) (j : ℕ) :
    (paired X j).relIndex (paired Y j) = ((X j).relIndex (Y j)) ^ 2 := by
  have hc := AddSubgroup.relIndex_mul_relIndex ⊥ (X j) (Y j) bot_le (h j)
  have hd := AddSubgroup.relIndex_mul_relIndex ⊥ (paired X j) (paired Y j)
    bot_le (paired_mono h j)
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at hc hd
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := paired X j))
  rw [hd]
  unfold paired
  rw [card_pair, card_pair, ← mul_pow, hc]

end

end SectionConjecture.LogBound.Register
