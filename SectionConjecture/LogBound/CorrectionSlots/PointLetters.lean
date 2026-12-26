import SectionConjecture.LogBound.CorrectionSlots.CollapseValue

/-!
# Point letters and retained letters of the physical alphabet

Pocode 148–193. The added operations use the constant basis
element and time, together with the digit, ramp, denominator,
shutter and factorial letters. Only the point coordinates are
removed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters PolyAction
open Equations.Jet JointPlan.Centres FactorialColumns MvPolynomial Finset
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {V : FI} {n : ℕ}

/-- Point coordinates in the physical output space. -/
def pointSlots (V : FI) : Set (output V) :=
  Set.range fun i : V.α => Sum.inl (Sum.inl i)

/-- The corresponding letters in the finite encoding. -/
def pointLetters (V : FI) : Set (ThetaLimit (arity V)) :=
  slot V '' pointSlots V

theorem slot_mem (i : output V) : slot V i ∈ pointLetters V ↔ i ∈ pointSlots V :=
  ⟨fun ⟨_, h, he⟩ => slot_injective he ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem point_mem (i : V.α) : slot V (.inl (.inl i)) ∈ pointLetters V :=
  (slot_mem _).mpr ⟨i, rfl⟩

theorem basis_out : slot V (.inl (.inr ())) ∉ pointLetters V := by
  rw [slot_mem]
  rintro ⟨i, hi⟩
  cases hi

theorem auxiliary_out (i : Fin 6) : slot V (.inr i) ∉ pointLetters V := by
  rw [slot_mem]
  rintro ⟨j, hj⟩
  cases hj

theorem unused_out (i : Fin (arity V)) : .x (.inr i) ∉ pointLetters V := by
  rintro ⟨_, ⟨j, rfl⟩, hj⟩
  cases hj

theorem selector_out : .v ∉ pointLetters V := by
  rintro ⟨_, ⟨j, rfl⟩, hj⟩
  cases hj

theorem ramp_out : .u ∉ pointLetters V := auxiliary_out 2

theorem shutter_out : .w ∉ pointLetters V := auxiliary_out 4

end
end SectionConjecture.LogBound.Coding.OutputJets
