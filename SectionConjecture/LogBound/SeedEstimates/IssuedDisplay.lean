import SectionConjecture.LogBound.SeedEstimates.LiveIssued
import SectionConjecture.LogBound.SeedEstimates.IntegralDisplay
import SectionConjecture.LogBound.SeedEstimates.CoordinateWeight

/-!
# A single integral display for the issued plan

Fix the integral change and the weights at the original root before
the compact landing, the slope and the retained measurements.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree SeedCategory FlagRealization
open FlagInterpolation hiding ht Maps
open Wire Wire.Register ValuedLattice Schanuel Circuit MarkedWires Arena DigitWindows LeafSeat
open CircleSeed M5 Active ScalarCopy.Labels JointPlan.DiskCentre ArchSlice
open Presentation CAT VolumeComparison Seating SeedCompilation Adapter LimitStates
open JointPlan.ProbeProducts JointPlan.Centres Transport.PeriodCalibration
open JointPlan.Centres.WireSide Active.Stage Requests
open scoped LaurentSeries Alphabet Grid

universe z v v'

variable {K : IntermediateField ℚ ℂ} {Z : SystemData} [Tangent.Current]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H}

/-- The rational comparison and the adapted basis are consequences
of the fixed plan. Return both the integral change and its complex cast. -/
theorem LivePlan.issued_display (s : LivePlan (admissible d B.selection) E)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (iE : d ≤ E)
    (T : Set E.1.A) (fin : T.Finite) :
    ∃ (basis : GL s.root.n.α ℤ) (b₁ : GL s.root.n.α ℂ),
      basis.val.map (Int.castRingHom ℂ) = b₁.val ∧
    ∃ wt : s.root.n.α → ℤ,
      s.root.weight.map (basis.val.map (Int.castRingHom ℚ)) = std (-wt) ∧
    let f := j.comp (Desk.arrow (show d.1 ≤ E.1 from iE))
    ∃ (cap mref : ℕ) (r : Z.X.H.A) (x : E.1.A), mref ≤ cap ∧ f.Inlet r ∧ HomeOn Z r ∧ x ≠ 0 ∧
      ∃ (N₀ m₀ : ℕ) (e : Fin m₀ ≃ s.root.n.α) (degrees : Fin m₀ → ℤ),
      ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
      ∃ win : (s.table π onto).Window s.plan, (∃ hm : win.m = m₀,
        win.order = (finCongr hm).trans e ∧ win.deg = degrees ∘ finCongr hm) ∧
        win.W = {v | v.y ∈ W} ∧ win.b = b₁ ∧ win.N = N₀ ∧ win.Specializes ∧ win.SourceGoal ∧
        LivePlan.IssuedOn.{z,v,v'} (B := B) (Z := Z) s W win wt cap mref f r T := by
  obtain ⟨basis, b₁, eq, wt, adapt⟩ := s.integral_display
  exact ⟨basis, b₁, eq, wt, adapt,
    LivePlan.issued.{z,v,v'} (B := B) s π onto good share hj iE T fin
      Coordinates.rational_flag basis b₁ eq wt adapt⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
