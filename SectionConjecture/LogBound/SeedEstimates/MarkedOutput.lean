import SectionConjecture.LogBound.SeedEstimates.TicketOutput

/-!
# Comparing the finite output at the measured mark

Trmark 299–318 and 372–378. On the probe side one prescribed
matrix serves all the marks of this issue. On the measurement
side lift the final change separately at each mark. Only the
action on the given band has to agree.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid MatrixApprox DigitWindows
open scoped Grid

/-- The full matrices in the ordered frame can vary above the
precision of the probe. Compare after reducing the corrected turn. -/
theorem Coordinates.marked_output (i : FI) :
    ∀ᵂ M, ∀ [BandRules M] {J : Type} [FrameIx J] [Fintype J] [DecidableEq J]
      (K : Band) (t : iGL ℤ_[2] J) (T P W : ★(GL i.α ℤ_[2])),
      ☆((⟨⬡(ixOf J), t⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,T⟩) →
      ☆(reduceP K P = reduceP K T * reduceP K W) →
      ∃ v : iGL ℤ_[2] J,
        ☆((⟨⬡(ixOf J), v⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,P * W⁻¹⟩) ∧
        K.pMap (asGL ℤ_[2] J v).val = K.pMap (asGL ℤ_[2] J t).val := by
  eventually M =>
  intro _ J _ _ _ K t T P W ht h
  obtain ⟨v, hv⟩ : ∃ v : iGL ℤ_[2] J,
      ☆((⟨⬡(ixOf J), v⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,P * W⁻¹⟩) := by
    transfer +merge [ht]
    cases ht
    exact ⟨_, rfl⟩
  refine ⟨v, hv, ?_⟩
  rw [‡(asGL_val ℤ_[2]), ‡(asGL_val ℤ_[2]), Band.pMap_asMat, Band.pMap_asMat]
  unfold Band.mapP
  transfer +merge [ht, hv, h]
  cases ht
  have same := eq_of_heq (Sigma.mk.inj hv).2
  rw [same, Band.rawP, Band.rawP, copP_eq, copP_eq]
  apply congrArg
  exact congrArg Units.val (show reduceP K (P * W⁻¹) = reduceP K T by
    rw [map_mul, h, map_inv, mul_inv_cancel_right])

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
