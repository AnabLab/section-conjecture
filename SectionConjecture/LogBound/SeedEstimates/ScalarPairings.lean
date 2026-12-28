import SectionConjecture.LogBound.SeedEstimates.ScalarBills
import SectionConjecture.LogBound.SeedEstimates.GridPairing
import SectionConjecture.LogBound.SeedEstimates.MovingGrades

/-!
# Period bounds for every scalar wire

Trcal 114–189. Once the speed is known, fix a depth for every format
before submitting its demand. Apply the edge estimate of that same
amplitude on every scalar band. The width bound covers every route
of the format, including the unused grades.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds TorusLevels
open scoped Grid Alphabet


open MumfordTate.Spec ArchSlice

namespace ScalarFormats

variable (s : ScalarFormats) (speed : ℕ → ℝ) (floor : s.Z → ℝ)

/-- This rank bound only counts the columns of the format. -/
def rankBound (z : s.Z) := ∑ j, Nat.card (s.ι z j)

/-- Leave a spare step at every rank used by the scalar tour. -/
def tourDepth (z : s.Z) : ℝ :=
  max (floor z) (∑ m ∈ Finset.range (s.rankBound z + 1), |speed m + 1|)

theorem floor_le (z : s.Z) : floor z ≤ s.tourDepth speed floor z := le_max_left ..

theorem speed_le (z : s.Z) (m : ℕ) (hm : m ≤ s.rankBound z) :
    speed m + 1 ≤ s.tourDepth speed floor z :=
  (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |speed i + 1|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
    (le_max_right ..))

variable [∀ z j, DecidableEq (s.ι z j)] [∀ z j, Fintype (s.ι z j)]
    [OriginalSpaceLaws] [Arena.Facts]
    {α : Type} {k : α → ℝ} {a : ∀ i, ThermalData (k i)}
    {U : Ultrafilter α} {grows : Tendsto k U atTop}
    {N : ℕ} {t : Therm} {W : Square (sequence a grows).B t}

/-- The same event covers every plan at the speed charged in its bill.
The tolerances are allowed to be chosen after the amplitude. -/
theorem tour_pairings {b : Bond}
    (grid : PeriodBounds.Grid.All (sequence a grows).K N speed b W)
    {η : α → ℝ} (positive : ∀ i, 0 < η i) (small : Tendsto η U (𝓝 0))
    (edge : ∀ᶠ i in U, ∀ j : ℤ, j.natAbs < N →
      Protocol.edgeH (Vec.line W i 0) j ≤ (η i)^2 * (Real.log (k i) / k i))
    (holes : s.Z → ℕ) {ε : s.Z → ℝ} (he : ∀ z, 0 < ε z) :
    ∀ᶠ i in U, ∀ z, ∀ {G : s.B z → ℕ → Type} {n : ℕ} (p : Plan G n) j,
      let w := band (s.ι z) p j
      ∀ x : Smooth (s.ι z j.1), x.B.L < N →
        BandPairing w (inBand w x) (a := a i) (Vec.line W i 0)
          (s.tourDepth speed floor z) (ε z * η i) (holes z) := by
  refine eventually_all.mpr fun z => ?_
  filter_upwards [grid_pairing grid positive small edge (s.rankBound z) (holes z)
    (s.speed_le speed floor z) (he z)] with i cost
  intro G n p j w x hx
  refine inBand_pairing w x cost ?_ hx
  rw [← Nat.card_eq_fintype_card]
  exact Finset.single_le_sum (f := fun j => Nat.card (s.ι z j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.1)

end ScalarFormats
end
end SectionConjecture.LogBound.SeedEstimates
