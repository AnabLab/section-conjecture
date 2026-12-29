import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic

/-!
# Ordinary slots shared across markings

Trsync 35–49. A slot records an argument profile and its occurrence
number within one marking. Distinct arguments stay distinct in each
marking, while independent markings can use the same slots.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ProfileSlots

noncomputable section

variable {P : Type*} (profiles : Finset P) (cap : ℕ)

/-- The number of slots is independent of the set of markings. -/
theorem card : Fintype.card (↥profiles × Fin cap) = profiles.card * cap := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

variable [DecidableEq P] {J : Type*} {A : J → Type*} [∀ j, Fintype (A j)]
    (arguments : ∀ j, A j → P) (hmem : ∀ j x, arguments j x ∈ profiles)
    (hcap : ∀ j, ∀ p ∈ profiles, Fintype.card {x // arguments j x = p} ≤ cap)

/-- Number each fibre separately. The same occurrence numbers can be
used again at the next marking. -/
def assign (j : J) : A j ↪ (↥profiles × Fin cap) :=
  let num (p : ↥profiles) : {x // arguments j x = p.val} ↪ Fin cap :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact hcap j p.val p.property))
  let label := Equiv.sigmaSubtypeFiberEquiv (arguments j) (· ∈ profiles) (hmem j)
  let pack : (Σ p : ↥profiles, {x // arguments j x = p.val}) ↪ Σ _ : ↥profiles, Fin cap :=
    (Function.Embedding.refl _).sigmaMap num
  label.symm.toEmbedding.trans (pack.trans (Equiv.sigmaEquivProd _ _).toEmbedding)

@[simp] theorem assign_profile (j : J) (x : A j) :
    (assign profiles cap arguments hmem hcap j x).1.val = arguments j x := rfl

/-- A bound for all arguments in one marking also bounds each fibre. -/
theorem occurrences_le (hsize : ∀ j, Fintype.card (A j) ≤ cap) (j : J) (p : P) :
    Fintype.card {x // arguments j x = p} ≤ cap :=
  (Fintype.card_subtype_le _).trans (hsize j)

/-- Assign slots using a uniform bound on the total arity of each marking. -/
def assignOfCard (hsize : ∀ j, Fintype.card (A j) ≤ cap) (j : J) :
    A j ↪ (↥profiles × Fin cap) :=
  assign profiles cap arguments hmem (fun j p _ => occurrences_le cap arguments hsize j p) j

@[simp] theorem assignOfCard_profile (hsize : ∀ j, Fintype.card (A j) ≤ cap)
    (j : J) (x : A j) :
    (assignOfCard profiles cap arguments hmem hsize j x).1.val = arguments j x := rfl

end

end SectionConjecture.LogBound.ProfileSlots
