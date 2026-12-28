import SectionConjecture.LogBound.TorusSelection.SiteInputs
import SectionConjecture.LogBound.InternalSheets.TraceFormat
import SectionConjecture.LogBound.TraceCharts.GateCloud

/-!
# The trace bound of a registered price

Trmark 437–479. The pile in the moving estimate is the one billed
before choosing a key. Reserve a single row bound on all these piles
at the actual pitch. Apply it after registration to the final format
and the region already fixed in the model.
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

open HodgeBounds InternalSheets TraceCharts

open Schanuel Presentation Circuit HodgeBounds.FourierGates ShiftedLattice
open OAI.AlgebraicGeometry.ZilberPink
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation Transport Adapter
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet
local instance traceSky : InterpolationSystem := recovery.sky

namespace PriceCert

variable {st : SourceTerms} {tf : ScalarFormats} (cert : PriceCert v st tf)
  (H : ℕ → ℝ) (jets length : ℕ → ℕ)

/-- The part of the row charge indexed by the moving bill. -/
def movingCharge (j : ℕ) (t : st.formats.Z) : ℝ :=
  DiagramBounds.size (cert.quote.reservation.bill t).invoice.recipe.pile *
    movingRate (H j) v.regime.C (jets j + 1) (length j)

/-- This is the function of the final format used for `PriceInputs.Emax`. -/
def traceControl (j : ℕ) : ℝ → ℝ :=
  (trace_format (cert.movingCharge H jets length j)).choose

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- One letter bound and rate serve every issued moving pile on the
list. Only the actual letter count and the registered format enter. -/
theorem trace_on_packet (d : PriceInputs q cert) (j : ℕ)
    (control : d.Emax j = cert.traceControl H jets length j)
    (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime)
    (trace : b.trace = MarkedCatalogue.TraceBounds.ofControl
      (d.R j) d.hC d.hc (d.Emax j b.plan.env.F))
    (m : ℕ) (hm : (m : ℝ) + 2 ≤ b.plan.env.F) :
    ∃ (m₀ : ℕ) (rate : ℝ), m ≤ m₀ ∧ (m₀ : ℝ) + 2 ≤ b.plan.env.F ∧
      (∀ t : st.formats.Z, DiagramBounds.size (cert.quote.reservation.bill t).invoice.recipe.pile *
        movingRate (H j) v.regime.C (jets j + 1) (length j) + b.plan.env.F ≤ rate) ∧
      b.trace = MarkedCatalogue.TraceBounds.ofControl (d.R j) d.hC d.hc
        (rowControl b.plan.env.F (rowRate m₀ rate)) := by
  obtain ⟨m₀, rate, lower, upper, prices, eq⟩ :=
    (trace_format (cert.movingCharge H jets length j)).choose_spec _ m hm
  refine ⟨m₀, rate, lower, upper, prices, ?_⟩
  rw [trace, control, traceControl, eq]

end PriceCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
