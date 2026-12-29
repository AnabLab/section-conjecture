import SectionConjecture.LogBound.SeedEstimates.ShiftDormant
import SectionConjecture.LogBound.SeedEstimates.VertexPlays
import SectionConjecture.LogBound.SeedEstimates.DisplayReading

/-!
# The two flags on the measured spins

After the last cold arrow the plan is in the numbered display.
For trmark 372–378 read its active flag at each nonzero phase
and the dormant flag at the displaced point. Both use the same
permutation to put the stage in the order of the probe.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport OrdinaryTree
open FlagInterpolation hiding ht Maps
open ScalarCopy.Labels (columns)
open scoped LaurentSeries

universe v

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}

local notation "J" => Ix.E (columns m)

/-- The root flags use the original column order of the adjusted lattice.
The centre may be selected separately for each measurement. -/
theorem Plan.plays.ordered_flags (d : Plan φ m B F) (l : d.Charts) (u : d.Curves)
    (N : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M] [Fintype J] [DecidableEq J]
      {S : Transport.Scale} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      (j : m.α ≃ J) (e : m.α ≃ I), Coordinates m j → Coordinates m e →
      ∀ {Ctr : Type v} (y : Ctr → ★P) (X : ComparisonFamily S.diagram I)
      (A : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) (Φ : NodeFrames S Ctr)
      (c : Ctr) (Z : GL I (★ℂ)) {p : ★ℝ → Prop} [Alcove p]
      (L : AnalyticFrame p J) (G : Tape (★ℂ) J),
      d.plays l u y X A D Φ → GradingAt B (y c) Z → ☆(Fits N (B ⬡(y c)).M.F) →
      (∀ z, z ≠ 0 → InSmallDisc p z → L.F z = asFlt ℂ J ✧(d.read l u ⬡(y c) z)) →
      G = asFlt ℂ J ✧((B ⬡(y c)).M.F) →
      let f := basisMap (★ℤ) (j.symm.trans e).symm
      (∀ z, z ≠ 0 → InSmallDisc p z →
        L.F z = push ((f.map zReal).map cxMap) (Φ c X A D z)) ∧
      G = push ((f.map zReal).map cxMap) (quiescent Z) := by
  eventually M =>
  intro _ _ _ _ _ S I _ _ _ j e hj he Ctr y X A D Φ c Z p _ L G plays grade fit active dorm f
  have back (U : Tape (★ℂ) J) :
      push ((f.map zReal).map cxMap) (push (basisMap (★ℂ) (j.symm.trans e)) U) = U := by
    unfold f
    rw [basisMap_map, basisMap_map, ← push_mul,
      basisMap_symm_mul, push_one]
  constructor
  · intro z hz hz'
    obtain ⟨H, hr, hH⟩ := plays c z hz
    rw [hH, ‡(Plan.isRead.move d l u) j e hj he (y c) z H hr, back]
    exact active z hz hz'
  · rw [‡(GradingAt.move_flag B N) j e hj he grade fit, back]
    exact dorm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
