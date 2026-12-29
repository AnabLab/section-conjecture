import SectionConjecture.LogBound.TorusSelection.ScheduledSource

/-!
# The scalar charts at the booked weights

Trcal 194–232. Keep the chart and the column names at issue. On the
measured line the visit must use these same names in this chart on a
fibre of the booked set. This permits the radius and weight comparisons
to use the actual frame price and probe of the original wire.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.TorusSelection.Coverage.ScheduleTemplates

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter PeriodCalibration
open SeedEstimates
open scoped Grid Alphabet

variable {S : ScheduleTemplates} {k η J ε : ℝ} {v : SeedEstimates.Program k η J ε}

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The chart, fibres and column names supporting a scalar test.
The weight comparison covers both the grid and the actual probe.
Only the columns at the landing are subject to the frame bound. -/
structure ScalarChart (b : TensorBand) (frame : ℝ) (weight : ℕ) where
  T : Type
  [space : TopologicalSpace T]
  P : MarkedLines T
  block : MarkedBlock P b.n
  chart : ArchChart block
  name : b.n → block.gen.Name
  fibres : Set T
  inhabited : fibres.Nonempty
  compact : IsCompact fibres
  punctured : P.Punctured
  plays : ∀ N : ℕ, weight < N → chart.Plays N
  probe : ∀ x, P.base x ∈ fibres → (chart.B x).L ≤ weight
  columns : ∀ x ∈ P.landing, P.base x ∈ fibres →
    ∀ i, FrameBound (chart.B x) (chart.F x) (block.gen.note (name i) x) frame

attribute [instance] ScalarChart.space

/-- At each booked wire take the chart at the frame and weight of
that very source, before any labels or phases are read. -/
abbrev Sources.Support (r : S.Sources v) :=
  ∀ z, ScalarChart (band v.ι v.p z) (r.source z).frame (r.source z).weight

/-- Existence of all the supporting charts on this issued mesh. -/
def Sources.supported (r : S.Sources v) : Prop := Nonempty r.Support

/-- A bound on the whole chart and on probes on its booked fibres. -/
def ScalarChart.InGrid {b : TensorBand} {frame : ℝ} {weight : ℕ}
    (a : ScalarChart b frame weight) (N : ℕ) : Prop :=
  a.chart.Plays N ∧ ∀ x, a.P.base x ∈ a.fibres → (a.chart.B x).L < N

variable {r : S.Sources v}

/-- Read the actual probe at the grid size supplied by the common
schedule. The choice of fibre can depend on the measurement. -/
theorem Sources.Support.grid (a : r.Support) {N : ℕ}
    (bound : ∀ i, (S.scalar i).weight < N) (z : v.B × Fin v.N) :
    (a z).InGrid N := by
  have lt := lt_of_le_of_lt (r.source z).used.2.2 (bound (r.source z).booked)
  exact ⟨(a z).plays N lt, fun x hx => ((a z).probe x hx).trans_lt lt⟩

end SectionConjecture.LogBound.TorusSelection.Coverage.ScheduleTemplates
end
