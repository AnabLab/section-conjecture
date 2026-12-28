import SectionConjecture.LogBound.TorusLevels.IssuePrices

/-!
# Reserve both sets of invoices before issuing a packet

Trcal 21–29, 97–112 and trchoice 371–425. Scalar and moving pages
may have different column types. Select one seat count and one depth
for the finite sets of pages. The demand for the scalar page can use
its own temperature interval.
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


/-- The scalar formats before the branch, marks and seating are known. -/
structure ScalarFormats where
  Z : Type
  [finite : Finite Z]
  page : Z → BlockShape
  B : Z → Type
  [blocks : ∀ z, Fintype (B z)]
  ι : ∀ z, B z → Type
  [indices : ∀ z b, Finite (ι z b)]
  temp : Z → Therm

attribute [instance] ScalarFormats.finite ScalarFormats.blocks ScalarFormats.indices

namespace TourFormats

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc}

local notation "accuracy" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d)

/-- The second invoice list, at the very same height and accuracy as
the moving pages. Retain the seat and strip estimates for each page. -/
structure ScalarBills (R : v.Reservation h d b hδ hB L) (s : ScalarFormats) where
  seats : ∀ z, SamplePages.Seats L (s.page z).W R.count
  bill : ∀ z, Budget (s.ι z) R.count (s.temp z).width R.J
    (wireAmplitude (s.ι z) R.count R.J (s.temp z)) accuracy
  room : ∀ z, Lengths.span ((R.count : ℝ) * R.count) (s.temp z).width R.J
    (accuracy / 4) ≤ R.regime.L

variable (v) (s : ScalarFormats) (h d b hδ hB L)

/-- The cusp floor may depend on the actual span. The two families
are independent and either may be empty. -/
theorem reserve_both (length : ℕ → ℝ → ℝ) (inner : ℕ → ℝ → ℝ → ℝ) :
    ∃ R : v.Reservation h d b hδ hB L, Nonempty (ScalarBills R s) ∧
      length R.count R.J ≤ R.span ∧ inner R.count R.J R.span ≤ R.cusp := by
  obtain ⟨n, ⟨seats, _, moving⟩, other⟩ :=
    ((SourceRecipe.reserve h d b hδ hB L v.recipe v.shape v.ι).and
      (SamplePages.uniform_seating L fun z => (s.page z).W)).exists
  obtain ⟨_, scalar⟩ := nativeBudgets h d b hδ hB s.ι (fun _ => n) s.temp
  obtain ⟨J, ⟨hJ, _, ⟨bills⟩, spans⟩, _, ⟨fixed⟩, widths⟩ := (moving.and scalar).exists
  obtain ⟨span, ⟨hl, hspan⟩, fit, wide⟩ :=
    (((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (length n J))).and
      (spans.and widths)).exists
  obtain ⟨C, hc, hC⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (inner n J span))).exists
  obtain ⟨_, eq, _, _, _, room, _⟩ := fit C hc
  obtain ⟨_, eq', _, _, _, room', _⟩ := wide C hc
  let R : v.Reservation h d b hδ hB L :=
    ⟨n, seats, J, hJ, bills, span, hl, C, hc, room.trans_eq eq⟩
  exact ⟨R, ⟨other, fixed, fun z => (room' z).trans_eq eq'⟩, hspan, hC⟩

end TourFormats
end
end SectionConjecture.LogBound.SeedEstimates
