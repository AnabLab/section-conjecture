import SectionConjecture.LogBound.TorusSelection.PricePackets
import SectionConjecture.LogBound.SeedEstimates.ScalarBills

/-!
# A physical reservation with the scalar pages

Trcal 21–29, trchoice 371–425 and trwindow 34–49. The two lists of
bills share the count, accuracy and depth used by the selected regime.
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

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
/-- Choose both sets of pages before the plans. The inner depth
pays for the grid and for the requested bound at this same span. -/
theorem source_with_scalar (s : SourceTerms) (t : ScalarFormats) (z : LocalAt u) :
    ∃ (v : BudgetAt z) (r : Quoted z s v), Nonempty (TourFormats.ScalarBills r.reservation t) := by
  obtain ⟨c, hc, grid⟩ := PhysicalPrograms.stage_geometry
  have hB := JointPlan.Frame.sourceCap_nonneg (S := u.shape) (width := u.band.width)
    (t := z.t₀) (ε := a.r.window.lambda₀)
  obtain ⟨r, bills, span, depth⟩ := s.formats.reserve_both (s := t) (2 * f.π.a) a.d
    a.r.window.toBand (hδ := z.hδ) (hB := hB) (L := s.L) s.length
    (fun n J L => max (s.inner n J L) ((c + 3 : ℕ) : ℝ))
  exact ⟨⟨_, r.span, r.cusp, le_rfl, r.hl, r.hc⟩,
    ⟨r, rfl, span, (max_le_iff.mp depth).1, c, hc, grid, (max_le_iff.mp depth).2,
      PhysicalPrograms.exponents _ _ _ _ _ r.hl r.hc⟩, bills⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
