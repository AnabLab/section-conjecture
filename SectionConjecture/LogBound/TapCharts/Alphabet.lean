import SectionConjecture.LogBound.RaySizes.Log

/-!
# The alphabets of an adapted chart

Section 16 and [S, cloud-templates]. A set-theoretic digit
chart on the dual of the register gives a product of alphabets.
Each size divides the register order, even when the alphabet
itself has no given group structure.
-/

namespace SectionConjecture.LogBound.TapCharts

noncomputable section
open Flags RaySizes
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} (c : Chart A n)


/-- The pair of symbols at the given column of the two-row chart. -/
abbrev Symbols (j : Fin n) := Set.range (c.u j) × Set.range (c.v j)

/-- The zeroth tap sees the whole input. Independence gives
surjectivity even for simultaneous prescriptions in both rows. -/
def encode : AddChar A ℂ ≃ ∀ j, Symbols c j :=
  Equiv.ofBijective (fun x j => (⟨_,x,rfl⟩, ⟨_,x,rfl⟩)) (by
    constructor
    · intro x y he
      apply c.inj
      · exact fun j _ hj => congrArg (fun z : ∀ i, Symbols c i => (z ⟨j,hj⟩).1.val) he
      · exact fun j _ hj => congrArg (fun z : ∀ i, Symbols c i => (z ⟨j,hj⟩).2.val) he
    · exact onto c Profile.zero 0)

variable [Finite A]

/-- Independent digits have joint size the original register order. -/
theorem size :
    (∏ j : Fin n, (Nat.card (Set.range (c.u j)) * Nat.card (Set.range (c.v j)))) =
      Nat.card A := by
  let := Fintype.ofFinite A
  have h := Nat.card_congr (encode c)
  rw [Nat.card_pi] at h
  simp only [Symbols, Nat.card_prod] at h
  rw [← h, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

/-- In particular the allowance on the full alphabet suffices
for every constituent. -/
theorem divides (j : Fin n) :
    Nat.card (Set.range (c.u j)) ∣ Nat.card A ∧
    Nat.card (Set.range (c.v j)) ∣ Nat.card A := by
  rw [← size c]
  have h := Finset.dvd_prod_of_mem
    (fun i : Fin n => Nat.card (Set.range (c.u i)) * Nat.card (Set.range (c.v i)))
    (Finset.mem_univ j)
  exact ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩

/-- Rearrange the full string of replicas without changing
a single symbol. The same reindexing works for every profile. -/
def split (J : Type) :
    (J → AddChar A ℂ) ≃
      ∀ j : Fin n, (J → Set.range (c.u j)) × (J → Set.range (c.v j)) :=
  (Equiv.piCongrRight (fun _ => encode c)).trans
    ((Equiv.piComm (fun _ j => Symbols c j)).trans
      (Equiv.piCongrRight fun _ => Equiv.arrowProdEquivProdArrow J _ _))

omit [Finite A] in
/-- At a tap, equality tests only the visible coordinates. -/
theorem symbols (p : Profile) (i : ℕ) (x y : AddChar A ℂ) :
    digits c p i x = digits c p i y ↔ ∀ j : Fin n,
      (i ≤ p.u j → (encode c x j).1 = (encode c y j).1) ∧
      (i ≤ p.v j → (encode c x j).2 = (encode c y j).2) := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  change above (c.u j) (p.u j) i x = above (c.u j) (p.u j) i y ∧
    above (c.v j) (p.v j) i x = above (c.v j) (p.v j) i y ↔ _
  simp only [Subtype.ext_iff]
  change _ ↔ (i ≤ p.u j → c.u j x = c.u j y) ∧ (i ≤ p.v j → c.v j x = c.v j y)
  unfold above
  split_ifs <;> simp_all

end
end SectionConjecture.LogBound.TapCharts
