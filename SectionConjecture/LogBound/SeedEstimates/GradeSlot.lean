import SectionConjecture.LogBound.SeedEstimates.WindowGrade
import SectionConjecture.LogBound.SeedEstimates.MovingGrades
import SectionConjecture.LogBound.SeedEstimates.SpinSheet

/-!
# The ordered return and its two directions

Remember the estimate, the return and the two directions after applying
the embedding. These data precede the spin. The marking of the sample
is computed by the same return as the two period flags.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Wire Wire.Register HodgeState ArchSlice Transport.PeriodCalibration Active
open Active.Stage
open scoped Grid Alphabet

open Availability Matrix PadCalculus ValuedLattice ScalarCopy.Labels
open JointPlan.ProbeProducts JointPlan.Centres
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation hiding ht Maps
open MarkedSystems FormalFlags
open OrdinaryTree LeafSeat

variable [Tangent.Current]

structure ReturnSlot where
  n : FI
  X : HodgeEstimate n
  p : EmbeddingReturn X.B.D
  a : X.ι → ℂ
  b : X.ι → ℂ

/-- The two directions in the coordinates of the displaced point. -/
def returnSlot {I : Type} [Fintype I] [DecidableEq I] (g : Displaced.Grade I) : ReturnSlot :=
  ⟨FI.of I, g.X, g.p, g.p.φ ∘ g.left, g.p.φ ∘ g.right⟩

def ReturnSlot.read (r : ReturnSlot) (s τ : ℂ) (j : ℤ) : Σ k : FI, Smooth k.α :=
  ⟨FI.of (r.n.α × r.n.α),
   (r.X.note r.p r.a s τ j).tensor (r.X.note r.p r.b s τ j).dual⟩

/-- The two notes form a single sample in the ordered product index. -/
theorem read_on_return :
    ∀ᵂ M, ∀ [IndexWorld M] {i : Ix} [Finite i.E] {X : EstimateFamily i}
      (p : X.Step) (a b : X.Slope) (s τ : ★ℂ) (j : ★ℤ),
      let m := ixOf (i.E × i.E)
      let y : Scale.Sm m := Displaced.pairSeed (i := i.E) ☆(X.note p a s τ j) ☆(X.note p b s τ j)
      ☆((⟨m, y⟩ : Σ k : FI, Smooth k.α) =
        ReturnSlot.read ⟨i, X, p, a, b⟩ s τ j) := by
  eventually M =>
  intro _ i _ X p a b s τ j m y
  dsimp only [y, m, Displaced.pairSeed, Displaced.tensSeed, Displaced.dualSeed]
  transfer +merge
  rfl

open FlagGeneration GeometricDetection Period CircleSeed.GeometricTree.Detector
open scoped Classical

/-- On the one-arc chart the second direction is zero, and the first
uses the coordinate evaluated at the landing of the same return. -/
theorem returnSlot_grade {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} (w : DetectorData X Y) (f : Pass H X.X.H) (a : Y.ι) (c : H.A)
    (ℓ : PrescribedBranch ℂ) (p : EmbeddingReturn H) :
    returnSlot (grade w f a c ℓ p) = ⟨n, Y, w.give (p.pass f), Pi.single a (H.eval p.y c), 0⟩ := by
  unfold returnSlot
  rw [grade_left, grade_right]
  rfl

end SectionConjecture.LogBound.SeedEstimates.M5
