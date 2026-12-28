import SectionConjecture.LogBound.TorusSelection.PricePackets
import SectionConjecture.LogBound.SeedEstimates.FrameFormats

/-!
# The physical bounds at the reserved budget

Trcal 238–246 and trchoice 89–104. The block shapes and the list of
frames are fixed before the two invoices. A single outer threshold
supplies the specialization disk and the slope bounds for all seeds.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

open SeedEstimates PricePlan OperandLetters

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- Reserve the region length of the actual register and the strip
for all ordered pairs of seats at this cap. -/
def SourceTerms.of_frames (z : LocalAt u) (F : FramePages.{0}) (lower : ℝ) :
    SourceTerms where
  formats := F.formats
  L := u.band.width / Real.log 2
  length n J :=
    let Bc := JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀
    let ε := Book.accuracy (allowance (z.δ / 100) Bc / 4 / 2) (5 * Request.count (2 * f.π.a) a.d)
    Lengths.span ((n : ℝ) * n) GridInputs.cap.width J (ε / 4)
  inner _ _ _ := lower

variable {s : SourceTerms} (r : Quoted z s v)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
/-- The strip charged here is exactly the one used by the moving
calibration on the original budget. -/
theorem Quoted.strip_room :
    let ε := Book.accuracy (allowance (z.δ / 100) v.Bc / 4 / 2)
      (5 * Request.count (2 * f.π.a) a.d)
    let n : ℝ := r.reservation.count
    Lengths.span (n * n) GridInputs.cap.width r.reservation.J (ε / 4) ≤ v.regime.L := by
  have heL : v.regime.L = r.reservation.span := congrArg BudgetAt.D₀ r.exact_budget
  have heB : v.Bc = JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀ :=
    congrArg BudgetAt.Bc r.exact_budget
  rw [heB, heL]
  exact r.reservation.room

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
/-- Put this event in the stage threshold, before selecting any
packet. The finite slopes are those of the scalar pools, priced
before the level and the label. -/
theorem BudgetAt.inner_slopes (v : BudgetAt z) {ι : Type} [Finite ι] (D : ι → ℝ) :
    ∀ᶠ i in atTop, let κ : ℝ := a.r.round.k i
      (∀ β ≤ v.regime.βmax, ∀ y : ℂ, ‖y‖ ≤ Real.exp (-v.regime.C * κ) →
        y ∈ specDom (κ ^ β)) ∧ ∀ j, D j ≤ v.regime.C * κ := by
  have hk : Tendsto (fun i => (a.r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp a.r.round.increasing.tendsto_atTop
  refine (hk.eventually (eventually_inner v.regime)).and (eventually_all.mpr fun j => ?_)
  filter_upwards [hk.eventually_ge_atTop (D j / v.regime.C)] with i hi
  exact (div_le_iff₀' v.regime.depth).mp hi

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
