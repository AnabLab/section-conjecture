import SectionConjecture.LogBound.SeedEstimates.FrameWindows
import SectionConjecture.LogBound.SeedEstimates.LiftedStops
import SectionConjecture.LogBound.TorusSelection.OfferedPrices

/-!
# Price the interpolated frames at the original stops

Trmark 155–220 and trcal 99–138. Use the designs and subdivision
counts of the chosen towers. Enlarge the compact reference sets
before the reservation. The strict weight cutoff covers all moving
grades and the independent scalar probes, including unused tags.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.TorusSelection.Coverage

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit SeedEstimates
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Topology
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open scoped Grid Alphabet


local instance instStopSpace : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instStopFacts : Arena.Facts := Arena.Facts.holds

namespace FrameList

variable (r : FramePages.{0})
    (y : ∀ z j, (r.formats.P z j).Y)
    (design : ∀ z j, PathDesign (r.formats.block z j).gen (y z j))
    (steps : ∀ z, r.B z → ℕ)
    (size : ∀ z, (Σ b, (r.frames z b).Tag) → ℝ)
    (d : ∀ z, r.B z → ℕ) (grade : r.Z → ℕ) {I : Type} [Finite I] (scalar : I → ℕ)

/-- One threshold for every order, also when one of the lists is empty. -/
theorem cutoff :
    ∃ n : ℕ, (∀ z b, d z b + d z b < n) ∧ (∀ i, scalar i < n) ∧ ∀ z, grade z ≤ n := by
  obtain ⟨u, hu⟩ := (Set.finite_range fun j : Σ z, r.B z => d j.1 j.2 + d j.1 j.2).bddAbove
  obtain ⟨v, hv⟩ := (Set.finite_range scalar).bddAbove
  obtain ⟨w, hw⟩ := (Set.finite_range grade).bddAbove
  refine ⟨max (max u v + 1) w, fun z b => lt_of_lt_of_le ?_ (le_max_left _ _),
    fun i => lt_of_lt_of_le ?_ (le_max_left _ _),
    fun z => (hw ⟨z, rfl⟩).trans (le_max_right _ _)⟩
  · exact Nat.lt_succ_of_le ((hu ⟨⟨z, b⟩, rfl⟩).trans (le_max_left _ _))
  · exact Nat.lt_succ_of_le ((hv ⟨i, rfl⟩).trans (le_max_right _ _))

/-- Specialize at `u.y`, `u.design`, and `u.tour.m` from
`stopsAtCentre` on each code. Each tag keeps its own path design. -/
def atStops : FrameList r.onWindows where
  name z j := Wire.ReferenceFeet.Places (r.index z j.1).α (steps z j.1)
  routes z j := Wire.ReferenceFeet.routes (design z j) (steps z j.1)
  size := size
  threshold := (cutoff r d grade scalar).choose

local notation "frames₀" => atStops r y design steps size d grade scalar

/-- One cutoff for every grade, the moving weights and the scalar
probes, using the same grid as the interpolated routes. -/
theorem at_stops_bounds {N : ℕ} (enough : (frames₀).threshold ≤ N) :
    (∀ z b, d z b + d z b < N) ∧ (∀ i, scalar i < N) ∧
      ∀ z, grade z ≤ N := by
  have hcut := (cutoff r d grade scalar).choose_spec
  constructor
  · exact fun z b => (hcut.1 z b).trans_le enough
  constructor
  · exact fun i => (hcut.2.1 i).trans_le enough
  · exact fun z => (hcut.2.2 z).trans enough

/-- These are the names used by `FramePages.window_seat`, before any
choices of the band or the new capacity. -/
theorem at_stops_names
    (names : ∀ z b j, (design z ⟨b, j⟩).name = (r.frames z b).G.name)
    (z : r.Z) (b : r.B z) (j : (r.frames z b).Tag) :
    ((frames₀).routes z ⟨b, j⟩).name = (r.frames z b).G.name :=
  names z b j

end FrameList
end SectionConjecture.LogBound.TorusSelection.Coverage
