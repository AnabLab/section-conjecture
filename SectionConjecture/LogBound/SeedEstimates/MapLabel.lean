import SectionConjecture.LogBound.SeedEstimates.PlanGraph
import SectionConjecture.LogBound.SeedEstimates.WireGraph
import SectionConjecture.LogBound.SeedEstimates.GeometricCoordinates

/-!
# The band order at a sum vertex

Trmark 298–318. The merge on the measured band is the nominated join
of the two adjacent issued bands. Both use the left factor first.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid
open DigitWindows (copZ copP)

theorem Coordinates.join (i j : FI) :
    ∀ᵂ M, ∀ [IndexWorld M] {I J : Type} [FrameIx I] [FrameIx J]
      (e : i.α ≃ I) (q : j.α ≃ J), Coordinates i e → Coordinates j q →
      ∀ K : Band, SameHom (K.merge (ixOf I) (ixOf J))
        (B := ☆(Band.regionWire K (FI.of (i.α ⊕ j.α))))
        (A := (Wire.prod ☆(Band.regionWire K i) ☆(Band.regionWire K j))) ☆(joinBands K i j) := by
  eventually M =>
  intro _ I J _ _ e q he hq K
  unfold SameHom Band.merge Band.inl Band.inr Hom.coprod Band.mapZ
  transfer +merge [he.1,hq.1]
  subst_vars
  rfl

/-- The matrix specified before choosing the measured frames. -/
theorem Coordinates.label (i j : FI) (f : Matrix j i ℤ) :
    ∀ᵂ M, ∀ {I J : Type} [FrameIx I] [FrameIx J]
      (K : Band) (F : Hom (K.line I) (K.line J)),
      ☆(HEq ⬡F (copZ K f)) →
      SameHom F (A := ☆(Band.regionWire K i)) (B := ☆(Band.regionWire K j)) ☆(copZ K f) := by
  eventually M =>
  intro I J _ _ K F hf
  unfold SameHom
  transfer +merge [hf]
  exact hf

/-- The leaf uses a dyadic matrix instead of a cleared rational one. -/
theorem Coordinates.reset_label (i j : FI) :
    ∀ᵂ M, ∀ {I J : Type} [FrameIx I] [FrameIx J]
      (K : Band) (F : Hom (K.line I) (K.line J)) (f : ★(Matrix j i ℤ_[2])),
      ☆(HEq ⬡F (copP K f)) →
      SameHom F (A := ☆(Band.regionWire K i)) (B := ☆(Band.regionWire K j)) ☆(copP K f) := by
  eventually M =>
  intro I J _ _ K F f hf
  unfold SameHom
  transfer +merge [hf]
  exact hf

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
