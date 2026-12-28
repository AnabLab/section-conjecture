import SectionConjecture.LogBound.SeedEstimates.PageRoom
import SectionConjecture.LogBound.TorusSelection.BudgetRoom
import SectionConjecture.LogBound.TorusSelection.PriceCert

/-!
# Both page error estimates at a common issued stage

Trchoice 348–425. Apply the two finite counts before any lifts or
residue patterns are chosen. The specialization disk and strip use
the very same reserved constants.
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

local instance instOriginalSeatStage : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instFactsSeatStage : Arena.Facts := Arena.Facts.holds

variable {s : SourceTerms} {t : ScalarFormats} (cert : PriceCert v s t)

/-- The names of the pages are fixed at reservation. The error tested
on a scalar page can be chosen later, below its indicated bound. -/
def PriceCert.AtStage (D : t.Z → ℝ) (i : ℕ) : Prop :=
  let ε := Book.accuracy (allowance (z.δ / 100) v.Bc / 4 / 2)
    (5 * Request.count (2 * f.π.a) a.d)
  let n : ℝ := cert.quote.reservation.count
  let κ := (a.r.round.k i : ℝ)
  0 < ε ∧ 0 ≤ cert.quote.reservation.J ∧
    Lengths.span (n * n) GridInputs.cap.width cert.quote.reservation.J
      (ε / 4) ≤ v.regime.L ∧
    (∀ β ≤ v.regime.βmax, ∀ y : ℂ, ‖y‖ ≤ Real.exp (-v.regime.C * κ) →
      y ∈ specDom (κ ^ β)) ∧
    (∀ j, √(Nat.card ((s.formats.recipe j).shape (s.formats.shape j)).J : ℝ) *
      (4 * Real.exp (-κ / 4)) ≤ ε / 32 * √(Real.log κ)) ∧
    ∀ j, ∀ δ ≤ D j, √(Nat.card (t.page j).J : ℝ) * δ ≤ ε / 16 * √(Real.log κ)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
theorem PriceCert.at_stage (D : t.Z → ℝ) :
    ∀ᶠ i in atTop, cert.AtStage D i := by
  have hk : Tendsto (fun i => (a.r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp a.r.round.increasing.tendsto_atTop
  have hB : 0 ≤ v.Bc := by
    rw [cert.quote.exact_budget]
    exact JointPlan.Frame.sourceCap_nonneg
  have he := Book.accuracy_pos (div_pos (div_pos
    (allowance_pos (div_pos z.hδ (by norm_num : (0 : ℝ) < 100)) hB)
    (by norm_num : (0 : ℝ) < 4)) (by norm_num : (0 : ℝ) < 2))
    (Book.groups_pos (2 * f.π.a) a.d)
  filter_upwards [hk.eventually (eventually_inner v.regime),
    hk.eventually (s.formats.page_room t D he)] with i inner pages
  exact ⟨he, cert.quote.reservation.nonneg, cert.quote.strip_room, inner, pages⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
