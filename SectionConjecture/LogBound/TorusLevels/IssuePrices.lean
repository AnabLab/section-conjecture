import SectionConjecture.LogBound.BoundaryCosts.CommonVisits
import SectionConjecture.LogBound.GridInputs.Assembly
import SectionConjecture.LogBound.SeedEstimates.RecipeSeats
import SectionConjecture.LogBound.TorusLevels.PhysicalPrograms

/-!
# The seats, budget and outer tariff before the first packet

Trmark 7–64, trcal 21–29, 97–112 and trchoice 348–405. Given the ordinary
source recipes and charts, use a single number of seats and one grid depth
before the regime. Allow arbitrary lower bounds on the span and cusp exponent.
The tariff comes from bounds on the issued wires, before any schedule.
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

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

universe u

/-- A finite set of shapes, including the labels for the ordinary charts.
The number of later addresses using each shape is unrestricted. -/
structure TourFormats where
  Z : Type
  [finite : Finite Z]
  Leaf : Z → Type u
  recipe : ∀ z, SourceRecipe (Leaf z)
  shape : ∀ z, Leaf z → BlockShape
  F : Z → Type
  [blocks : ∀ z, Fintype (F z)]
  ι : ∀ z, F z → Type
  [dec : ∀ z b, DecidableEq (ι z b)]
  [indices : ∀ z b, Fintype (ι z b)]
  Tag : ∀ z, F z → Type
  [tags : ∀ z b, Finite (Tag z b)]
  T : ∀ z, (Σ b, Tag z b) → Type
  [top : ∀ z j, TopologicalSpace (T z j)]
  P : ∀ z j, MarkedLines (T z j)
  block : ∀ z j, MarkedBlock (P z j) (ι z j.1)
  chart : ∀ z j, ArchChart (block z j)
  base : ∀ z j, Set (T z j)
  compact : ∀ z j, IsCompact (base z j)
  punctured : ∀ z j, (P z j).Punctured

attribute [instance] TourFormats.finite TourFormats.blocks TourFormats.dec TourFormats.indices
  TourFormats.tags TourFormats.top

namespace TourFormats

variable (v : TourFormats) (h d : ℕ) (b : Scales.Band) {δ Bc : ℝ} (hδ : 0 < δ) (hB : 0 ≤ Bc)
  (L : ℝ)

/-- Common room on the actual physical regime. The bills have exactly
the accuracy used for the five comparisons, including all lifts. -/
structure Reservation (v : TourFormats) (h d : ℕ) (b : Scales.Band)
    {δ Bc : ℝ} (hδ : 0 < δ) (hB : 0 ≤ Bc) (L : ℝ) where
  count : ℕ
  seats : ∀ z, SamplePages.Seats L ((v.recipe z).shape (v.shape z)).W count
  J : ℝ
  nonneg : 0 ≤ J
  bill : ∀ z, Budget (v.ι z) count GridInputs.cap.width J
    (wireAmplitude (v.ι z) count J GridInputs.cap)
    (Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2) (5 * Request.count h d))
  span : ℝ
  hl : 0 < span
  cusp : ℝ
  hc : 0 < cusp
  room : Lengths.span ((count : ℝ) * count) GridInputs.cap.width J
      (Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2) (5 * Request.count h d) / 4)
    ≤ (PhysicalPrograms.regime b h d hδ hB hl hc).L

/-- Expose the exact regime used for the arithmetic calendar. -/
abbrev Reservation.regime {v : TourFormats} {h d : ℕ} {b : Scales.Band}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {L : ℝ} (r : v.Reservation h d b hδ hB L) : Construction.Regime :=
  PhysicalPrograms.regime b h d hδ hB r.hl r.hc

/-- First choose the cap, then reserve all finite shapes together.
The lower bounds can depend on the chosen seat count and depth. -/
theorem reserve (length inner : ℕ → ℝ → ℝ) :
    ∃ r : v.Reservation h d b hδ hB L, length r.count r.J ≤ r.span ∧
      inner r.count r.J ≤ r.cusp := by
  obtain ⟨n, seats, _, depths⟩ :=
    (SourceRecipe.reserve h d b hδ hB L v.recipe v.shape v.ι).exists
  obtain ⟨J, hJ, _, ⟨bill⟩, spans⟩ := depths.exists
  obtain ⟨span, ⟨hl, length_le⟩, works⟩ :=
    (((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (length n J))).and spans).exists
  obtain ⟨C, hc, inner_le⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (inner n J))).exists
  obtain ⟨w, hw, _, _, _, paid, _⟩ := works C hc
  exact ⟨⟨n, seats, J, hJ, bill, span, hl, C, hc, paid.trans_eq hw⟩, length_le, inner_le⟩

end TourFormats

/-- Numerical bounds for the issued wires, independently of a mode.
The exponent of height growth is distinct from the time-axis divisor. -/
structure WireLimits where
  D : ℝ
  H : ℝ
  u : ℝ
  t : ℝ
  C : ℝ
  m : ℕ
  n₀ : ℕ
  C₀ : ℕ
  height : 0 < m
  route : 0 ≤ D
  cost : 0 ≤ H
  lower : 0 < u
  sampling : 0 < t
  upper : 0 ≤ C

/-- The calibration and minimum mesh sizes, common to every later use. -/
structure WireLimits.Tariff (r : WireLimits) where
  G : ℝ
  M₀ : ℕ
  price : ArchSlice.OuterTariff r.D r.H r.u r.t r.C r.m r.n₀ r.C₀ G M₀

/-- Fix the tariff before matching, selection or a successful draw. -/
def WireLimits.tariff (r : WireLimits) : r.Tariff := by
  let h := ArchSlice.outer_tariff r.m r.n₀ r.C₀ r.height r.route r.cost r.lower r.sampling r.upper
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

end
end SectionConjecture.LogBound.SeedEstimates
