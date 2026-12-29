import SectionConjecture.LogBound.SeedEstimates.ScalarRegistration
import SectionConjecture.LogBound.SeedEstimates.ScalarPairings

/-!
# Pairings on the booked scalar program

Trcal 114–189. The grid test runs once per format, before the program
or the permutation of its marked columns is known. The equality at issue
places the actual band under that same rank bound. In particular the
pairing at the measured mark may be supplied after choosing the grid.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds TorusLevels
open scoped Grid Alphabet
open MumfordTate.Spec ArchSlice

variable {J α : ℝ}

/-- Count each block once, independently of the length of the tour. -/
def ScalarSeat.columns (x : ScalarSeat J α) : ℕ :=
  letI := x.labels
  ∑ j, Nat.card (x.ι j)

/-- The actual band uses the original block selected by its first index. -/
theorem Program.band_card {k η : ℝ} (x : Program k η J α) (j : x.B × Fin x.N) :
    Nat.card (band x.ι x.p j).n ≤ x.scalarSeat.columns := by
  exact Finset.single_le_sum (f := fun b => Nat.card (x.ι b))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.1)

/-- Test each pairing in the enumeration of this particular band. -/
def AtBand {k : ℝ} {a : ThermalData k} {t : Therm} (W : GridW a t)
    (N h : ℕ) (D ε : ℝ) (w : TensorBand) : Prop :=
  ∀ B : Pairing w.n, B.L < N → PairingBounds w B W D ε h

namespace TourFormats.ScalarBills

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (inv : ScalarBills R s)

local notation "accuracy" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d)

variable [OriginalSpaceLaws] [Arena.Facts]
    {ι : Type} {k : ι → ℝ} {a : ∀ i, ThermalData (k i)}
    {U : Ultrafilter ι} {grows : Tendsto k U atTop}
    {N : ℕ} {t : Therm} {W : Square (sequence a grows).B t}

/-- At the depth reserved for the scalar tag, get the pairing estimate
for every program with this ticket, including the one re-read at the
chosen embedding. A probe with weight below the grid is enough. -/
theorem booked_pairings {speed : ℕ → ℝ} {bond : Bond}
    (grid : PeriodBounds.Grid.All (sequence a grows).K N speed bond W)
    {η : ι → ℝ} (positive : ∀ i, 0 < η i) (small : Tendsto η U (𝓝 0))
    (edge : ∀ᶠ i in U, ∀ j : ℤ, j.natAbs < N →
      Protocol.edgeH (Vec.line W i 0) j ≤ (η i)^2 * (Real.log (k i) / k i))
    (floor : s.Z → ℝ) (holes : s.Z → ℕ) {ε : s.Z → ℝ} (he : ∀ z, 0 < ε z) :
    ∀ᶠ i in U, ∀ z, ∀ {η' : ℝ} (x : Program (k i) η' R.J accuracy),
      x.scalarSeat = inv.scalarSeat z → ∀ j,
      AtBand (a := a i) (Vec.line W i 0) N (holes z)
        (s.tourDepth speed floor z) (ε z * η i) (band x.ι x.p j) := by
  refine eventually_all.mpr fun z => ?_
  filter_upwards [grid_pairing grid positive small edge (s.rankBound z) (holes z)
    (s.speed_le speed floor z) (he z)] with i cost
  intro η' x tag j
  have rank : x.scalarSeat.columns = s.rankBound z := congrArg ScalarSeat.columns tag
  apply cost (band x.ι x.p j)
  letI : Fintype (band x.ι x.p j).n := (band x.ι x.p j).I.fin
  rw [← Nat.card_eq_fintype_card]
  exact (x.band_card j).trans_eq rank

end TourFormats.ScalarBills
end SectionConjecture.LogBound.SeedEstimates
end
