import SectionConjecture.LogBound.CorrectionSlots.PointLetters
import SectionConjecture.LogBound.CorrectionSlots.JetProjection

/-!
# The finite response after setting the point slots to one

Pocode 148–193. The value of the collected polynomial in ambient
jets is the projection of the old response at the modified centre.
All other letters retain their independent displacements.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters PolyAction
open Equations.Jet JointPlan.Centres FactorialColumns MvPolynomial Finset
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {V : FI} {n : ℕ}

variable (z : output V → ℂ) (d : ℕ)

theorem reset_aux (i : Fin 6) :
    reset (pointSlots V) z (.inr i) = z (.inr i) :=
  ite_eq_right ((slot_mem _).not.mp (auxiliary_out i))

theorem reset_basis :
    reset (pointSlots V) z (.inl (.inr ())) = z (.inl (.inr ())) :=
  ite_eq_right ((slot_mem _).not.mp basis_out)

theorem project_aux (i : Fin 6) :
    project d (pointSlots V) (Ambient.coord d (reset (pointSlots V) z) (.inr i)) =
      Ambient.coord d z (.inr i) := by
  rw [project_coord, ite_eq_right ((slot_mem _).not.mp (auxiliary_out i))]

theorem project_letter :
    project d (pointSlots V) ∘ letter d (reset (pointSlots V) z) =
      specialize (pointLetters V) (letter d z) := by
  funext idx
  rw [Function.comp_apply, specialize]
  have he (i : output V) :
      project d (pointSlots V) (letter d (reset (pointSlots V) z) (slot V i)) =
        if slot V i ∈ pointLetters V then 1 else letter d z (slot V i) := by
    rw [slot_mem]
    have h (x : output V → ℂ) :
        letter d x (slot V i) = Ambient.coord d x i := by
      rcases i with a | a
      · simp [letter, slot]
      · fin_cases a <;> rfl
    rw [h, h, project_coord]
  cases idx with
  | x i =>
    cases i with
    | inl i =>
      obtain ⟨a, rfl⟩ := (Fintype.equivFin (withBasis V).α).surjective i
      exact he (.inl a)
    | inr i => simp [letter, unused_out]
  | v => simp [letter, selector_out]
  | t => exact he (.inr 0)
  | b => exact he (.inr 1)
  | u => exact he (.inr 2)
  | c => exact he (.inr 3)
  | w => exact he (.inr 4)
  | j => exact he (.inr 5)

theorem project_response (u : IntegerEncodingPolynomial (arity V)) (r K : ℕ) :
    project d (pointSlots V) (response (letter d (reset (pointSlots V) z)) r K u) =
      response (letter d z) r K (collapse (pointLetters V) u) := by
  rw [collapse_response ramp_out, ← project_letter]
  exact map_response ((project d (pointSlots V)).restrictScalars ℚ) u _ r K

end
end SectionConjecture.LogBound.Coding.OutputJets
