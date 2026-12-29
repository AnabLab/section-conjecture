import SectionConjecture.LogBound.SeedEstimates.ScalarRegistration
import SectionConjecture.LogBound.SeedEstimates.ScalarDemands
import SectionConjecture.LogBound.SeedEstimates.MarkerBank

/-!
# The scalar banks on a common grid

Trcal 114–189. The chosen tag controls the whole budget, including the
amplitude. Apply the bank bound before choosing the actual scalar program
and use its format equality to recover both estimates at that program.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds TorusLevels
open scoped Grid Alphabet

namespace ScalarSeat

variable {J α : ℝ} (x : ScalarSeat J α)

/-- A single tolerance for every position in every plan of this format. -/
def Banked {k : ℝ} {a : ThermalData k} {t : Therm} (W : GridW a t) (e : ℝ) : Prop :=
  letI := x.labels
  letI := x.finite
  ∀ {R : x.B → ℕ → Type} (p : Plan R x.N) z,
    bank (band x.ι p z) W J ≤ e / 5 * √(Real.log k)

/-- The amplitude comparison and the resulting cost use the same budget. -/
def Costs (L : ℕ) (D : ℝ) (M : ℕ) (c : WireCost) : Prop :=
  letI := x.labels
  letI := x.finite
  ∃ h : wireAmplitude x.ι x.N J x.temp ≤ x.A,
    x.budget.wireCost (T := x.temp) h L D M = c

end ScalarSeat

namespace TourFormats.ScalarBills

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (inv : ScalarBills R s)
    (len : s.Z → ℕ) (depth : s.Z → ℝ) (M : s.Z → ℕ)

local notation "accuracy" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d)

/-- Recover the very cost charged in the scalar demand, at every embedding. -/
theorem booked_cost {k η : ℝ} (z : s.Z) (x : Program k η R.J accuracy)
    (book : x.scalarSeat = inv.scalarSeat z) :
    ∃ h : wireAmplitude x.ι x.N R.J x.temp ≤ x.A,
      x.budget.wireCost (T := x.temp) h (len z) (depth z) (M z) =
        inv.cost len depth M z := by
  change x.scalarSeat.Costs (len z) (depth z) (M z) (inv.cost len depth M z)
  rw [book]
  exact ⟨le_rfl, rfl⟩

variable [OriginalSpaceLaws] [Arena.Facts]
    {ι : Type} {k : ι → ℝ} {a : ∀ i, ThermalData (k i)}
    {U : Ultrafilter ι} {grows : Tendsto k U atTop}
    {N : ℕ} {t : Therm} {W : Square (sequence a grows).B t}

/-- Select one grid event for all tags. The plan and the label ordering
are those of the program read after choosing this event. -/
theorem booked_banks (grid : GridBounds (sequence a grows).K N W) :
    ∀ᶠ i in U, ∀ z, ∀ {η : ℝ} (x : Program (k i) η R.J accuracy),
      x.scalarSeat = inv.scalarSeat z → ∀ j,
        bank (band x.ι x.p j) (Vec.line W i 0) R.J ≤
          (inv.cost len depth M z).e / 5 * √(Real.log (k i)) := by
  filter_upwards [all_banks s.ι (fun _ => R.count) R.J (inv.cost len depth M) grid]
    with i pay
  intro z η x tag j
  have use : x.scalarSeat.Banked (Vec.line W i 0) (inv.cost len depth M z).e := by
    rw [tag]
    intro G p
    exact pay z p _ rfl
  exact use x.p j

end TourFormats.ScalarBills
end SectionConjecture.LogBound.SeedEstimates
end
