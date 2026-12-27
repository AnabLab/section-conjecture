import SectionConjecture.LogBound.ShutterPairs.Priced

/-!
# Enlarge the field of the moving gates

Trchoice 22–28 and Proof-ScalarJunction. Keep the prescribed
embedding and all marked constants at the scalar junction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters VolumeComparison Puiseux
open Coding.OutputJets ShutterMonomials
open scoped Classical

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)

/-- Enlarge the field already chosen for the moving gates, including
the image of the prescribed base embedding and finitely many marked
constants. The embedding in the algebraic closure is unchanged. -/
theorem cover (E : IntermediateField ℚ qbar) [FiniteDimensional ℚ E]
    {J : Type} [Finite J] (a : J → qbar) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧ E ≤ K ∧
      ∃ (ι : F →+* K) (x : J → K), (algebraMap K qbar).comp ι = φ ∧
        ∀ j, algebraMap K qbar (x j) = a j := by
  let E₁ := φ.toRatAlgHom.fieldRange
  let f : F →ₐ[ℚ] E₁ := φ.toRatAlgHom.codRestrict E₁.toSubalgebra (fun x => ⟨x, rfl⟩)
  have h₁ : FiniteDimensional ℚ E₁ := by
    apply FiniteDimensional.of_surjective f.toLinearMap
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let E₂ := IntermediateField.adjoin ℚ (Set.range a)
  have h₂ : FiniteDimensional ℚ E₂ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let K := E ⊔ E₁ ⊔ E₂
  have hf (x : F) : φ x ∈ K :=
    (show E₁ ≤ K from le_sup_right.trans le_sup_left) ⟨x, rfl⟩
  have ha (j : J) : a j ∈ K :=
    (show E₂ ≤ K from le_sup_right) (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
  exact ⟨K, inferInstance, le_sup_left.trans le_sup_left,
    φ.codRestrict K hf, fun j => ⟨a j, ha j⟩, rfl, fun _ => rfl⟩

end
end SectionConjecture.LogBound.ShutterRoots
