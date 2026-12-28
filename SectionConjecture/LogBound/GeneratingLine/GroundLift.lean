import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Lifting a prescribed number field through the chosen complex embedding. -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open Polynomial

/-- The algebraically closed ground field contains a copy of the prescribed
number field on which the given embedding reads every constant identically. -/
theorem exists_ground_lift {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (σ : k →+* ℂ) (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] :
    ∃ (j : F →+* k) (F₀ : IntermediateField ℚ k), FiniteDimensional ℚ F₀ ∧
      (∀ x : F, σ (j x) = x) ∧ ∀ x : F, j x ∈ F₀ := by
  have h : F ≤ σ.toRatAlgHom.fieldRange := by
    intro x hx
    obtain ⟨p, hp, he⟩ := Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x, hx⟩ : F)
    apply (IsAlgClosed.splits _).mem_range_of_isRoot (i := σ)
      (hp.map (algebraMap ℚ k)).ne_zero
    rw [map_map, RingHom.ext_rat (σ.comp (algebraMap ℚ k)) (algebraMap ℚ ℂ),
      IsRoot, eval_map, ← aeval_def]
    change aeval (F.val ⟨x, hx⟩) p = 0
    rw [aeval_algHom_apply, aeval_def, he, map_zero]
  let e := σ.toRatAlgHom.equivFieldRange
  let j := e.symm.toAlgHom.comp (IntermediateField.inclusion h)
  refine ⟨j.toRingHom, j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional,
    fun x => ?_, fun x => ⟨x, rfl⟩⟩
  exact congrArg Subtype.val (e.apply_symm_apply (IntermediateField.inclusion h x))

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
