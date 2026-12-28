import SectionConjecture.LogBound.SeedEstimates.FrameFormats
import OAI.NumberTheory.Transcendence.PeriodSystems.EquivariantFunctions

/-!
# Compact neighbourhoods on the issued frame

Trmark 155–174. The disk visits need neighbourhoods of the marked
references on the original sheet. Enlarge their compact sets before
reserving the formats. Keep the same frames and determinant bounds.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds MarkedSystems Groups Transport.PeriodCalibration
open ArchSlice Wire.Letters CircleSeed OrdinaryTree RootedSweep Topology
open Schanuel Presentation CAT Circuit HodgeBounds.DiagramBounds
open scoped Grid Alphabet

local instance instDigitFrameWindows : Digit := ⟨2, Nat.prime_two⟩

namespace RootedSweep.FrameCover

/-- Use the inverse branch through the specified mark. -/
theorem compact_window {I : Type} [Fintype I] [DecidableEq I] {N d : ℕ}
    (F : FrameCover I N d) (j : F.Tag) (compact : IsCompact (F.V j)) :
    ∃ K, IsCompact K ∧ K ∈ 𝓝ˢ (F.V j) := by
  let : LocallyCompactSpace F.J.Pt := PeriodSystems.AffineProbe.locallyCompactSpace_solutions
  let : WeaklyLocallyCompactSpace F.T := by
    constructor
    intro x
    obtain ⟨e, hx, _⟩ := F.cov.isLocalHomeomorph x
    obtain ⟨V, hc, hi, sub⟩ := exists_compact_subset e.open_target (e.map_source hx)
    refine ⟨e.symm '' V, hc.image_of_continuousOn (e.symm.continuousOn.mono sub), ?_⟩
    have h := e.symm.image_mem_nhds (e.map_source hx) (mem_interior_iff_mem_nhds.mp hi)
    rwa [e.left_inv hx] at h
  obtain ⟨K, hK, h⟩ := exists_compact_superset compact
  exact ⟨K, hK, subset_interior_iff_mem_nhdsSet.mp h⟩

end RootedSweep.FrameCover

namespace FramePages

variable (r : FramePages)

/-- Choose these sets once for all the orders on this menu. -/
def windows (z : r.Z) (b : r.B z) (j : (r.frames z b).Tag) : Set (r.frames z b).T :=
  ((r.frames z b).compact_window j (r.compact z b j)).choose

/-- The tag type and the covered marked space are unchanged. -/
def onWindows : FramePages where
  Z := r.Z
  Leaf := r.Leaf
  recipe := r.recipe
  n := r.n
  B := r.B
  index := r.index
  N := r.N
  bound := r.bound
  frames z b := { r.frames z b with V := r.windows z b }
  tags := r.tags
  compact z b j := ((r.frames z b).compact_window j (r.compact z b j)).choose_spec.1

/-- The chart neighbourhood required by the disk visits, on the same
cover as the measured rows and the grid test. -/
theorem window_at (z : r.Z) {N d : ℕ}
    (large : ∀ b, r.N z b ≤ N ∧ r.bound z b ≤ d)
    (b : r.B z) (j : (r.frames z b).Tag)
    {x : (r.frames z b).T} (hx : x ∈ (r.frames z b).V j) :
    (r.onWindows.measured z large (r.onWindows.formats.base z) b).V j ∈ 𝓝 x :=
  mem_nhdsSet_iff_forall.mp
    ((r.frames z b).compact_window j (r.compact z b j)).choose_spec.2 x hx

variable {L : ∀ z, (Σ b, (r.frames z b).Tag) → Type}
    (c : ∀ z j, ShearRoutes (r.formats.block z j).gen (L z j))

/-- Apply the column bounds on the entire compact neighbourhood
without shrinking the issued sets after sampling. -/
theorem window_columns (m : TourFormats.Caps (r.onWindows.routes c))
    (z : r.Z) {N d : ℕ} (large : ∀ b, r.N z b ≤ N ∧ r.bound z b ≤ d)
    (b : r.B z) (j : (r.frames z b).Tag) (A : Region)
    (names : (c z ⟨b, j⟩).name = (r.frames z b).G.name) :
    let F := r.onWindows.measured z large (r.onWindows.formats.base z) b
    ∀ y ∈ F.P.landing, F.P.base y ∈ F.V j → ∀ i,
      FrameBound (F.G.chart.B y) (F.G.chart.F y) (F.G.block.gen.note (F.G.name i) y)
        (m.M z b) := by
  intro F y hy hv i
  exact r.onWindows.columns c m z b j A names y hy
    (subset_of_mem_nhdsSet (m.mem z ⟨b, j⟩) hv) i

end FramePages
end SectionConjecture.LogBound.SeedEstimates
