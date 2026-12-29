import SectionConjecture.LogBound.SeedEstimates.ResetOrder

/-!
# Output coordinates of the issued ticket

Trmark 299–318. Use the lift of the change at the last vertex before
applying the measured return. Record the exact product in the ordered
Betti basis, as well as the homomorphism on the finite output.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid MatrixApprox DigitWindows
open scoped Grid

/-- The inverse acts first. The matrix for the measured result is the
original return times that very inverse on the right. -/
theorem Coordinates.ticket_output (i : FI) :
    ∀ᵂ M, ∀ [BandRules M] {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
      (K : Band) (u : iGL ℤ_[2] I) (P W : ★(GL i.α ℤ_[2])),
      ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,P⟩) →
      ∃ (v : iGL ℤ_[2] I) (D : GL I (★ℤ_[2])),
        ☆((⟨⬡(ixOf I), v⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,P * W⁻¹⟩) ∧
        asGL ℤ_[2] I v = asGL ℤ_[2] I u * D⁻¹ ∧
        SameHom (K.pMap D⁻¹.val) (A := ☆(Band.regionWire K i)) (B := ☆(Band.regionWire K i))
          ☆(cop (reduceP K W)⁻¹.val) := by
  eventually M =>
  intro _ I _ _ _ K u P W hu
  obtain ⟨w, hw⟩ : ∃ w : iGL ℤ_[2] I,
      ☆((⟨⬡(ixOf I), w⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,W⟩) := by
    transfer +merge [hu]
    cases hu
    exact ⟨_, rfl⟩
  refine ⟨✧(u * w⁻¹), asGL ℤ_[2] I w, ?_, ?_, ?_⟩
  · transfer +merge [hu, hw]
    cases hu
    cases hw
    rfl
  · rw [‡(asGL_inv ℤ_[2]), ‡(asGL_mul ℤ_[2])]
    congr 1
    transfer +merge
    rfl
  · rw [‡(asGL_inv ℤ_[2]), ‡(asGL_val ℤ_[2]), Band.pMap_asMat]
    unfold SameHom Band.mapP
    transfer +merge [hw]
    cases hw
    rw [← map_inv]
    change HEq (copP K W⁻¹.val) _
    rw [copP_eq]
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
