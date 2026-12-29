import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import OAI.NumberTheory.Transcendence.Groups.RSys.Monoidal

/-!
# Interchanging the last two tensor factors of a panel

Step 7b on #2721. On `((X ⊗ A) ⊗ A)` the two copies of `A` are interchanged by one map of
panels: associate to the right, tensor the identity of `X` with the swap of `A ⊗ A`, and
associate back. In both the rational Betti and the de Rham frame its matrix is the permutation
matrix of the interchange.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker
open PeriodBounds MarkedSystems FormalFlags
open KummerPanel

variable {H : Hall} {h : ℕ}

/-- Interchange the two rightmost factors of a triple tensor, on both
the rational Betti and de Rham coordinates of the same panel map. -/
theorem tensor_interchange {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] (X : Panel 2 H I) (A : Panel 2 H J) :
    let B := (X.tensor A).tensor A
    let τ : ((I × J) × J) ≃ ((I × J) × J) :=
      (Equiv.prodAssoc _ _ _).trans
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
          (Equiv.prodAssoc _ _ _).symm)
    ∃ f : B.Map B, f.β = basisMap ℚ τ ∧ f.dR = basisMap H.A τ := by
  intro B τ
  have key : ∀ (R : Type) [CommRing R],
      basisMap R ((Equiv.prodAssoc I J J).symm : _ → _) *
        ((1 : Matrix I I R) ⊗ₖ basisMap R (Equiv.prodComm J J : _ → _)) *
        basisMap R (Equiv.prodAssoc I J J : _ → _) = basisMap R τ := by
    intro R _
    rw [← MatrixApprox.basisMap_id, Groups.RSys.Pred.basisMap_kronecker,
      ← MatrixApprox.basisMap_comp, ← MatrixApprox.basisMap_comp]
    rfl
  exact ⟨((MarkedSystems.Panel.ReindexedSystem.assoc X A A).symm.map.comp
    ((MarkedSystems.Panel.Map.id X).tensor
      (MarkedSystems.Panel.ReindexedSystem.swap A A).map)).comp
    (MarkedSystems.Panel.ReindexedSystem.assoc X A A).map, key ℚ, key H.A⟩

end SectionConjecture.LogBound.PeriodFlags
