import SectionConjecture.LogBound.SeedEstimates.RateOrders
import SectionConjecture.LogBound.SeedEstimates.BandTour

/-!
# Uniform prices for the ordinary chart tags

Trmark 164–182 and trcal 114–189. The names and the integral matrices
belong to the tags of each fixed format. Pick the column neighbourhoods
before issuing. Every later region uses these same finite enumerations.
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

variable (v : TourFormats)

/-- The index set of the band depends only on the block. -/
abbrev indexSet (z : v.Z) (b : v.F z) : Groups.FI :=
  { α := v.ι z b, dec := Classical.typeDecidableEq _, fin := Fintype.ofFinite _ }

/-- Use the index enumeration of every later region. Only the index
enters the block and its chart. -/
abbrev cardBand (z : v.Z) (b : v.F z) : TensorBand :=
  ⟨v.indexSet z b, Region.dark 0⟩

abbrev onBlock (z : v.Z) (j : Σ b, v.Tag z b) :=
  inBandBlock (v.cardBand z j.1) (v.block z j)

abbrev onChart (z : v.Z) (j : Σ b, v.Tag z b) :=
  inBandChart (v.cardBand z j.1) (v.chart z j)

/-- One route for each ordinary tag. The grade and later choices
of plan and sheet play no role in assigning the route. -/
structure Routes where
  labels : ∀ z, (Σ b, v.Tag z b) → Type
  route : ∀ z j, BandRoutes (v.cardBand z j.1) (v.onBlock z j) (labels z j)
  plays : ∀ z j, ∃ N, (v.chart z j).Plays N

variable {v} (c : Routes v)

/-- A single frame bound per block, with one neighbourhood per tag. -/
structure Caps where
  M : ∀ z, v.F z → ℝ
  U : ∀ z j, Set (v.T z j)
  pos : ∀ z b, 0 ≤ M z b
  mem : ∀ z j, U z j ∈ 𝓝ˢ (v.base z j)
  columns : ∀ z j (A : Region),
    BandColumns ⟨v.indexSet z j.1, A⟩ (v.onChart z j) (c.route z j) (U z j) (M z j.1)

theorem Routes.caps : Nonempty (Caps c) := by
  have aux (z : v.Z) (b : v.F z) :=
    reserve_band_columns (v.indexSet z b) (J := v.Tag z b)
      (P := fun l => v.P z ⟨b, l⟩) (B := fun l => v.onBlock z ⟨b, l⟩)
      (fun l => v.onChart z ⟨b, l⟩) (fun l => v.base z ⟨b, l⟩)
      (Z := fun l => c.labels z ⟨b, l⟩) (fun l => c.route z ⟨b, l⟩)
      (fun l => (c.plays z ⟨b, l⟩).imp fun _ h => inBandChart_plays (v.cardBand z b) _ h)
      (fun l => v.compact z ⟨b, l⟩)
  choose M U pos mem columns using aux
  exact ⟨M, fun z j => U z j.1 j.2, pos, fun z j => mem z j.1 j.2,
    fun z j A => columns z j.1 A j.2⟩

/-- Compute the determinant with the same enumeration used by the reference walk. -/
def routeDet (b : TensorBand) {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {X : BandBlock b P} {Z : Type} (c : BandRoutes b X Z) : ℕ := c.mat.det.natAbs

variable {c} (m : Caps c) (r : WireLimits)

/-- Data of the finite list, before the wire speed is known. The
size is the affine bound of the reference vertices on these tags. -/
def Caps.Framed (size : ∀ z, (Σ b, v.Tag z b) → ℝ)
    (holes : ∀ z, (Σ b, v.Tag z b) → ℕ) (a : v.Bounds r) : Prop :=
  1 ≤ a.N ∧
  (∀ z b, radius (v.indexSet z b) GridInputs.cap.width (m.M z b) ≤ a.floor z) ∧
  ∀ z j, holes z j ≤ a.holes z ∧ routeDet (v.cardBand z j.1) (c.route z j) ≤ a.det z ∧
    size z j ≤ a.floor z

variable (size : ∀ z, (Σ b, v.Tag z b) → ℝ) (holes : ∀ z, (Σ b, v.Tag z b) → ℕ)

/-- The conclusion of the finite threshold lemma on these tags.
The column radii are taken over all blocks below, even those without tags. -/
def Thresholds : Prop :=
  ∃ (N : ℕ) (h d : v.Z → ℕ) (floor : v.Z → ℝ),
    (∀ n ≥ N, ∀ z j, (v.chart z j).Plays n) ∧
    (∀ z, r.C ≤ floor z ∧ (r.C₀ : ℝ) ≤ floor z) ∧
    ∀ z j, holes z j ≤ h z ∧ routeDet (v.cardBand z j.1) (c.route z j) ≤ d z ∧
      size z j ≤ floor z ∧ (0 : ℝ) ≤ floor z

/-- Enlarge the floor by a finite maximum over the blocks of each
format. No witness in a tag set is needed to pay for its block. -/
theorem Caps.bounds (source : Thresholds (c := c) r size holes) :
    ∃ a : v.Bounds r, Caps.Framed m r size holes a := by
  obtain ⟨N, h, d, D, play, large, paid⟩ := source
  have sup (z : v.Z) := (Set.finite_range (fun b =>
    radius (v.indexSet z b) GridInputs.cap.width (m.M z b))).bddAbove
  choose M hi using sup
  let a : v.Bounds r :=
    { N := max 1 N, holes := h, det := d, floor := fun z => max (D z) (M z)
      plays := fun n hn => play n ((le_max_right _ _).trans hn)
      large := fun z => ⟨(large z).1.trans (le_max_left _ _),
        (large z).2.trans (le_max_left _ _)⟩ }
  exact ⟨a, le_max_left _ _, fun z b => (hi z ⟨b, rfl⟩).trans (le_max_right _ _),
    fun z j => ⟨(paid z j).1, (paid z j).2.1, (paid z j).2.2.1.trans (le_max_left _ _)⟩⟩

end SectionConjecture.LogBound.SeedEstimates.TourFormats
