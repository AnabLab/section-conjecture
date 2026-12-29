import SectionConjecture.LogBound.SeedEstimates.MapLabel
import SectionConjecture.LogBound.SeedEstimates.ReadGraph

/-!
# The two changes on an issued leaf

Trmark 298–318 and 372–378. Read the issued reset and the observed
change in the order of the same leaf. The zero turn retained at the
vertex is their product. This comparison precedes the choice of phase.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid MatrixApprox
open DigitWindows (copP)
open scoped Grid

/-- The measured frame takes the issued column to the actual zero turn.
Both finite wire maps retain their original order. -/
theorem Coordinates.reset_action (i : FI) :
    ∀ᵂ M, ∀ [BandRules M] {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
      (K : Band) (x : iGL ℤ_[2] I) (p d : ★(GL i.α ℤ_[2])) (f : ★(Matrix i i ℤ_[2])),
      ☆((⟨⬡(ixOf I), x⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) →
      ☆(d.val * f = p.val) →
      ∃ (D : GL I (★ℤ_[2])) (F : Matrix I I (★ℤ_[2])),
        D.val * F = (asGL ℤ_[2] I x).val ∧
        SameHom (K.pMap D.val) (A := ☆(Band.regionWire K i)) (B := ☆(Band.regionWire K i))
           ☆(copP K d.val) ∧
        SameHom (K.pMap F) (A := ☆(Band.regionWire K i)) (B := ☆(Band.regionWire K i))
           ☆(copP K f) := by
  eventually M =>
  intro _ I _ _ _ K x p d f hx hf
  obtain ⟨u, v, hu, hv⟩ : ∃ (u : iGL ℤ_[2] I) (v : iMat ℤ_[2] I I),
      ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,d⟩) ∧
      ☆((⟨⬡(ixOf I), v⟩ : Σ n : FI, Matrix n n ℤ_[2]) = ⟨i,f⟩) := by
    transfer +merge [hx]
    cases hx
    exact ⟨_, _, rfl, rfl⟩
  refine ⟨asGL ℤ_[2] I u, asMat ℤ_[2] I I v, ?_, ?_, ?_⟩
  · lin_transfer [hx,hu,hv,hf]
    intro hx hu hv hf
    cases hx
    cases hu
    cases hv
    exact hf
  · rw [‡(asGL_val ℤ_[2]), Band.pMap_asMat]
    unfold SameHom Band.mapP
    transfer +merge [hu]
    cases hu
    rfl
  · rw [Band.pMap_asMat]
    unfold SameHom Band.mapP
    transfer +merge [hv]
    cases hv
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
