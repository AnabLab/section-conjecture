import SectionConjecture.LogBound.SeedEstimates.FrameFormats
import SectionConjecture.LogBound.SeedEstimates.ReservedRates
import SectionConjecture.LogBound.SeedEstimates.IssuedVisits

/-!
# The price and chart data of an issued seat

Trchoice 348–425. The chart, column order, temperature bill and page
size are fixed before the sample. Retaining them together makes the
price and grid tests transport along a single equality of records.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit CalibratedSides Construction
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open MarkedSystems Groups MarkedCharts HallFrames GeneratingLine
open TourFormats CircleSeed OrdinaryTree RootedSweep Topology
open scoped Grid Alphabet

local instance : Digit := ⟨2, Nat.prime_two⟩
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

open HodgeBounds.DiagramBounds HodgeBounds.FourierGates HodgeState
open Seating Arena SeedCompilation PassiveWindows ProductDisks PriceBounds TorusLevels

/-- The part of an ordinary issue read by the simultaneous price tests. -/
structure SeatFormat (J ε : ℝ) where
  B : Type
  [fin : Fintype B]
  I : B → FI
  m : ℕ
  N : ℕ
  det : ℕ
  cover : ∀ j, FrameCover (LeafSeat.cols I j) N det
  budget : Budget (LeafSeat.cols I) m GridInputs.cap.width J
    (wireAmplitude (LeafSeat.cols I) m J GridInputs.cap) ε

attribute [instance] SeatFormat.fin

namespace FramePages

variable (r : FramePages) {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} (res : r.formats.Reservation h d b hδ hB L)
    (z : r.Z) {N det : ℕ} (large : ∀ j, r.N z j ≤ N ∧ r.bound z j ≤ det)

local notation "accuracy" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d)

/-- Enlarge the numerical bounds on each band and retain the original
compact sets. The recorded invoice is exactly the one on the format. -/
def seatFormat : SeatFormat res.J (accuracy) where
  B := r.B z
  I := r.index z
  m := res.count
  N := N
  det := det
  cover := r.measured z large (r.formats.base z)
  budget := res.bill z

/-- No choice of a new neighbourhood is needed after taking the grid test. -/
theorem seat_grid {k : ℝ} {a : ThermalData k} (W : GridW a GridInputs.cap)
    {e ρ H : ℝ} (grid : OnGrid (r.formats.ι z) res.count W res.J e ρ
      (Located (r.formats.chart z) (r.formats.base z) H k)) :
    let F := r.seatFormat res z large
    OnGrid (LeafSeat.cols F.I) F.m W res.J e ρ
      (Located (Tag := fun j => (F.cover j).Tag) (T := fun j => (F.cover j.1).T)
        (P := fun j => (F.cover j.1).P) (β := fun j => (F.cover j.1).G.block)
        (fun j => (F.cover j.1).G.chart) (fun j => (F.cover j.1).V j.2) H k) :=
  grid

end FramePages
end SectionConjecture.LogBound.SeedEstimates
