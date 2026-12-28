import SectionConjecture.LogBound.SeedEstimates.CentreMeasure
import SectionConjecture.LogBound.SeedEstimates.FuelMeasured

/-!
# Read the root at the displaced Betti grading

Stillness cancels the spin and reset in the original comparison.
Only the dormant flag uses the displaced matrix. The active flag
continues to read the original ordinary curves.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows OrdinaryTree
open scoped LaurentSeries Alphabet

universe v w

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {d : Plan φ m B F} {l : d.Charts} {u : d.Curves}

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {Ctr : Type v}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    {y : Ctr → ★P}
    {pk : Ctr → S.Pick}
    {a : ★ Arena} {t : Temp} {β : ★ℝ} {r : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog S.k) a t} {μ : Measure S.k β r N b.toValuedLattice}
    {K : Band} {c : Ctr} {wβ : β ∈ Set.Icc S.b₀ S.b₁} {L : Type} {ph : L → S.Phase β}
    {U : Wire} {x : L → U.Register a}

theorem Plan.plays.measured_at_centre {m : ℕ} {Ψ : NodeFrames S Ctr} {Z : CentreMatrix S Ctr}
    (h : d.plays l u y X A D Ψ) (fixed : X.Still)
    (cost : centreCosts pk Ψ Z X A D m)
    (read : centreReads pk Ψ Z b μ K c wβ ph x X A D) :
    d.rootMeasured l u (y c) (pk c) (atCentre X (Z c X)) D b μ K ph x := by
  choose H hH eq using fun j => h c _ (ph j).nonzero
  refine ⟨H, hH, fun j => ?_, read.congr fun j => ?_⟩
  · simpa only [bettiCase, atCentre, fixed.spin, Units.val_one, push_one, eq] using
      (cost c wβ (ph j)).good
  · have one : X.across (pk c) (ph j).turn (pk c) 0 = 1 := by
      rw [ComparisonFamily.across, fixed.move (pk c) (ph j).turn 0, mul_inv_cancel]
    simp only [one, bettiCase, atCentre, fixed.spin, Units.val_one, push_one, eq]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
