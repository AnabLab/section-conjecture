import SectionConjecture.LogBound.SeedEstimates.ActualFrames

/-!
# Moving frames on the books of the issued menu

Trmark 155–220 and trcal 114–189. Retain one family of speed-indexed
orders on the actual reservation. The numerical tariff may depend
on the common rank, size and cusp rates. Each open uses at least
the floor already required for this grid.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.FramePages

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit CalibratedSides Construction
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Topology
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable (r : FramePages) {L : ∀ z, (Σ b, (r.frames z b).Tag) → Type}
    (c : ∀ z j, ShearRoutes (r.formats.block z j).gen (L z j))


    (size : ∀ z, (Σ b, (r.frames z b).Tag) → ℝ) (threshold : ℕ)
    {p q : ℕ} {b : Scales.Band} {δ Bc L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
    (R : r.formats.Reservation p q b hδ hB L₀)

/-- The routes, speed and wire bounds retained by the price predicate.
Both the chart columns and the pairing see these particular caps. -/
structure ReservedRates (w : WireLimits) (T₀ : ℕ → ℝ) where
  caps : Caps (r.routes c)
  N : ℕ
  rank : ℕ
  rates : GridInputs.CuspRates N rank
  bounds : r.formats.Bounds w
  framed : caps.Framed w size (fun z j => (r.frames z j.1).C.holes.card) bounds
  enough : threshold ≤ N
  same : bounds.N = N
  covers : ∀ z b, (r.frames z b).C.holes.card ≤ bounds.holes z ∧
    r.N z b ≤ N ∧ r.bound z b ≤ bounds.det z
  columns : ∀ z b, Fintype.card (LeafSeat.cols (r.index z) b) ≤ rank
  index : r.Z ↪ ℕ
  book : ∀ speed, Orders R bounds w.tariff speed
  fixed : ∀ speed z, (book speed).index z = index z ∧ (book speed).rank z = rank
  depth : ∀ (vr : Grid.Rates), vr = rates.rates → ∀ z j,
    (book vr.speed).depth z ≤ max (bounds.floor z) rates.u ∧
    max (bounds.floor z) rates.u ≤ T₀ j

/-- Select the bounds before the day's offers. The floor for a list
can include any additional charge required by the scalar formats. -/
theorem reserve_prices
    (limits : ∀ N rank, GridInputs.CuspRates N rank → WireLimits)
    (lower : ℕ → ℝ) :
    ∃ (w : WireLimits) (T₀ : ℕ → ℝ) (a : r.ReservedRates c size threshold R w T₀),
      w = limits a.N a.rank a.rates ∧ ∀ j, lower j ≤ T₀ j := by
  obtain ⟨caps, N, rank, rates, h, d, floor, hN, hc, hr, next⟩ := r.rates c size threshold
  let w := limits N rank rates
  obtain ⟨bounds, framed, eq, holes, det, _, use⟩ := next w
  obtain ⟨index, book, H, fixed, fee⟩ := use R
  let T₀ := fun j => max (lower j) H
  have covers : ∀ z b, (r.frames z b).C.holes.card ≤ bounds.holes z ∧
      r.N z b ≤ N ∧ r.bound z b ≤ bounds.det z := by
    rw [holes, det]
    exact hc
  let a : r.ReservedRates c size threshold R w T₀ :=
    ⟨caps, N, rank, rates, bounds, framed, hN, eq, covers, hr, index, book, fixed,
      fun vr hvr z j => ⟨(fee vr hvr z).1, (fee vr hvr z).2.trans (le_max_right _ _)⟩⟩
  exact ⟨w, T₀, a, rfl, fun _ => le_max_left _ _⟩

end SectionConjecture.LogBound.SeedEstimates.FramePages
