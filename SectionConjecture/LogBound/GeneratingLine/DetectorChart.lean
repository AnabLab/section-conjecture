import SectionConjecture.LogBound.GeneratingLine.GeneratingModel
import SectionConjecture.LogBound.SeedEstimates.ChosenFoot
import SectionConjecture.LogBound.SeedEstimates.TargetDisk

/-!
# The chart and table on the same detector line

Trmark 155–220. Use both actual projections at the named landing.
Choose the notes before either an embedding or a foot, and retain
the marking of the ordered family for the price comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration RootedSweep MarkedCharts HallFrames
open SectionConjecture.LogBound.LegendreBlock

local instance detectorChartDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {Y : Availability.HodgeEstimate I} {m : ℕ} {J : Hall}
    {L : IntermediateField ℚ ℂ} {e v : Option Y.ι ⊕ Option Y.ι → L}
    {Q : Formula e v} {C : Cage J} {hF : L ≤ J.E}
    {b : Option Y.ι ⊕ Option Y.ι → J.A} (d : Projections Y.B C Q b hF)
    (span : d.Everywhere Y.V.toArithmeticSystem) (good : Y.Good m)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    (p : Placement C P (fun t => (π t).toRingHom))
    {integral : (Diagonal.system Y.V d.left d.right).Integral}
    {levels : ∀ n : ℕ, Torsor C.W.A (GL (I × I) (ZMod (2 ^ n)))}
    (tower : ∀ n, LevelTorsors.IsFrameTorsor integral.onAnchorZ n (levels n))
    (cusp : C.cusp) (large : C.large)

local notation "A" => diagonal_of_section p good.periodVariation d.agree
local notation "B" => Diagonal.marked (A) (And.right (And.right (span p)))
local notation "G" => Diagonal.chart (A) (And.right (And.right (span p)))
local notation "M" => p.block (chosen tower) (B) cusp large
local notation "fr" => p.frames (chosen tower) (B) cusp large

/-- All markings over this geometric family read the same table.
There is no need to choose a preferred initial lift. -/
theorem detector_table (β : J.A →+* qbar) :
    (M).ShownOn Set.univ (fun t => (π t).toRingHom) (fr) ∧
    ∃ notes : (M).Notes,
      ∀ (σ : qbar →+* ℂ) (t : T), (π t).toRingHom = σ.comp β →
        (M).MatchesFrame notes β σ t (fr) :=
  ⟨placed_shown p (A) (span p).2.2 (chosen tower) cusp large,
    placed_notes p (A) (span p).2.2 (chosen tower) cusp large d.agree β⟩

variable (a₁ a₂ : Arc Y.B) {r : ℕ} (ready : Y.flower.Ready r)

local notation "V₀" => TensorPresentation.tensor (SeedFamily.Ready.side ready a₁)
  (TensorPresentation.dual (SeedFamily.Ready.side ready a₂))

/-- These are the two chart comparisons of the issued disk. The
filtration is read at the mark actually used by the frame table. -/
theorem detector_chart {N : ℕ} (hN : (V₀).B.L ≤ N) :
    (G).Plays N ∧ (∀ y, (G).B y = (V₀).B) ∧
      ∀ y, (G).F y = (V₀).F (across (F := Y.flower) a₁ a₂ d.left d.right (p.mark y)) :=
  ⟨Diagonal.plays (A) (span p).2.2 hN (span p).1 (span p).2.1, fun _ => rfl, fun _ => rfl⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
