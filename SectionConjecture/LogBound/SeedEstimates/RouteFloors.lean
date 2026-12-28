import SectionConjecture.LogBound.SeedEstimates.ChartCosts

/-!
# Reserve the ordinary charts before choosing a wire speed

Trmark 164–182 and trcal 114–189. Take the bounds at the actual route
matrices and vertices of every tag. Neither the menu nor any particular
block needs to contain a tag.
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

variable {v : TourFormats} (c : Routes v) (r : WireLimits)
    (size : ∀ z, (Σ b, v.Tag z b) → ℝ) (holes : ∀ z, (Σ b, v.Tag z b) → ℕ)

/-- Enlarge the one flag threshold to cover all chart tags and take
the three numerical bounds on the original finite lists. -/
theorem Routes.thresholds : Thresholds (c := c) r size holes := by
  choose n hn using c.plays
  obtain ⟨N, hN⟩ := (Set.finite_range
    (fun x : Σ z, Σ b, v.Tag z b => n x.1 x.2)).bddAbove
  choose h hh using fun z => (Set.finite_range (holes z)).bddAbove
  choose d hd using fun z => (Set.finite_range (fun j : Σ b, v.Tag z b =>
    routeDet (v.cardBand z j.1) (c.route z j))).bddAbove
  choose M hM using fun z => (Set.finite_range (size z)).bddAbove
  refine ⟨N, h, d, fun z => max (max r.C (r.C₀ : ℝ)) (M z), ?_, ?_, ?_⟩
  · intro m hm z j
    have le : n z j ≤ m := (hN ⟨⟨z, j⟩, rfl⟩).trans hm
    exact { hn z j with fits := fun x => ((hn z j).fits x).mono le }
  · exact fun _ => ⟨(le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩
  · exact fun z j => ⟨hh z ⟨j, rfl⟩, hd z ⟨j, rfl⟩,
      (hM z ⟨j, rfl⟩).trans (le_max_right _ _),
      r.upper.trans ((le_max_left _ _).trans (le_max_left _ _))⟩

/-- One choice of neighbourhoods and one price envelope work with
the original routes at every later region. -/
theorem Routes.framed :
    ∃ (m : Caps c) (a : v.Bounds r), m.Framed r size holes a := by
  obtain ⟨m⟩ := c.caps
  exact ⟨m, m.bounds r size holes (c.thresholds r size holes)⟩

end SectionConjecture.LogBound.SeedEstimates.TourFormats
