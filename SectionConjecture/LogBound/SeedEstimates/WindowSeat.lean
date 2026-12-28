import SectionConjecture.LogBound.SeedEstimates.FrameWindows
import SectionConjecture.LogBound.SeedEstimates.SeatFormat
import SectionConjecture.LogBound.SeedEstimates.FramePrices

/-!
# Disk visits on the reserved seat

Trmark 155–220. The bounds in the price record give the frame cover
of the seat. The same covered sets are neighbourhoods at all of the
old marked points, and the same names give the columns on these sets.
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

local instance instDigitWindowSeat : Digit := ⟨2, Nat.prime_two⟩
local instance instOriginalWindowSeat : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instFactsWindowSeat : Arena.Facts := Arena.Facts.holds

open HodgeBounds.DiagramBounds HodgeBounds.FourierGates HodgeState
open Seating Arena SeedCompilation PassiveWindows ProductDisks PriceBounds TorusLevels


namespace FramePages

variable (r : FramePages) {L : ∀ z, (Σ b, (r.frames z b).Tag) → Type}
    (c : ∀ z j, ShearRoutes (r.formats.block z j).gen (L z j))
    {size : ∀ z, (Σ b, (r.frames z b).Tag) → ℝ} {threshold : ℕ}
    {h d : ℕ} {b : Scales.Band} {δ Bc L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
    {R : r.onWindows.formats.Reservation h d b hδ hB L₀}
    {w : WireLimits} {T₀ : ℕ → ℝ}
    (a : r.onWindows.ReservedRates c size threshold R w T₀)

/-- Apply the bounds to the original point in the tag and to every later
landing in the issued window. The rank bound is at every speed. -/
theorem window_seat (z : r.Z) (b : r.B z) (j : (r.frames z b).Tag)
    (A : Region) (names : (c z ⟨b, j⟩).name = (r.frames z b).G.name) :
    let seat := r.onWindows.seatFormat R z (fun b => (a.covers z b).2)
    let F := seat.cover b
    (∀ x ∈ (r.frames z b).V j, F.V j ∈ 𝓝 x) ∧
    (∀ y ∈ F.P.landing, F.P.base y ∈ F.V j → ∀ i,
      FrameBound (F.G.chart.B y) (F.G.chart.F y) (F.G.block.gen.note (F.G.name i) y)
        (a.caps.M z b)) ∧
    (∀ speed, Fintype.card (LeafSeat.cols seat.I b) ≤ (a.book speed).rank z) ∧
    F.C.holes.card ≤ a.bounds.holes z := by
  refine ⟨fun _ hx => r.window_at z (fun b => (a.covers z b).2) b j hx,
    r.window_columns c a.caps z (fun b => (a.covers z b).2) b j A names, ?_, (a.covers z b).1⟩
  intro speed
  rw [(a.fixed speed z).2]
  exact a.columns z b

end FramePages
end SectionConjecture.LogBound.SeedEstimates
