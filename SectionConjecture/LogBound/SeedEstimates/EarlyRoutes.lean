import SectionConjecture.LogBound.SeedEstimates.RouteFloors

/-!
# Fix the chart threshold before bounding the wire rates

Fxgrid 31–47 and trcal 114–189. The weight cutoff for the cusp
speeds must precede the wire limits. Keep all the neighbourhoods and
bounds from the original chart, raising only the final depth floor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.TourFormats

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Topology Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {v : TourFormats} (c : Routes v)
    (size : ∀ z, (Σ b, v.Tag z b) → ℝ) (holes : ∀ z, (Σ b, v.Tag z b) → ℕ)

/-- The chart data and the threshold can be used in `fixed_speeds`
before the numerical wire limits have been selected. The two lower
bounds on the floor are the only dependence on the new prices. -/
theorem Routes.before_rates :
    ∃ (m : Caps c) (N : ℕ) (h d : v.Z → ℕ) (D : v.Z → ℝ), 1 ≤ N ∧
      ∀ r : WireLimits, ∃ a : v.Bounds r, m.Framed r size holes a ∧
        a.N = N ∧ a.holes = h ∧ a.det = d ∧
        ∀ z, a.floor z = max (D z) (max r.C (r.C₀ : ℝ)) := by
  -- The preliminary chart floor only has to majorize zero.
  let base : WireLimits := ⟨0, 0, 1, 1, 0, 1, 0, 0, by decide, le_rfl, le_rfl,
    zero_lt_one, zero_lt_one, le_rfl⟩
  obtain ⟨m, b, hb⟩ := c.framed base size holes
  refine ⟨m, b.N, b.holes, b.det, b.floor, hb.1, fun r => ?_⟩
  let a : v.Bounds r := {
    N := b.N, holes := b.holes, det := b.det, plays := b.plays
    floor := fun z => max (b.floor z) (max r.C (r.C₀ : ℝ))
    large := fun _ => ⟨(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩ }
  refine ⟨a, ⟨hb.1, fun z j => (hb.2.1 z j).trans (le_max_left _ _), ?_⟩,
    rfl, rfl, rfl, fun _ => rfl⟩
  intro z j
  obtain ⟨hn, hd, hs⟩ := hb.2.2 z j
  exact ⟨hn, hd, hs.trans (le_max_left _ _)⟩

end SectionConjecture.LogBound.SeedEstimates.TourFormats
