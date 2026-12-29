import SectionConjecture.LogBound.TorusExpansion.ReservedTableBridge
import SectionConjecture.LogBound.TorusSamples.SampledReference

/-!
# The actual columns at a translated arc marking

The omitted step may change when the arc marking is translated.
The field, selectors and full displacement still come from the same row.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples.Reserved

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
attribute [local instance] Place.field

variable {S : MarkedWires.Shape} {h R : ℕ} {v w : Place} {ev : Even h}

/-- At the target of `Row.sampled_reference`, padding at the identity leaves
the original list of monomial multiples. On a reserved chart, compose the
first equality with `equations_reservedGenerators` for the same cleared list. -/
theorem Row.sampled_columns (row : Row S h R v) (path : Paths h) (arc : PeriodMarking ev)
    (source : LiftGeometry S ev R w) (d : ℕ) (W : FI) :
    let target := row.sampled path arc
    ∀ (rank : source.chart.SameRanks target.chart)
      (omitEq : target.omitted d = source.omitted d) (hR : 0 < R),
      let A₀ := source.data target d 0 0 0 0 0 rank omitEq hR
      let A := FactorialColumns.onColumns row.chart.equationGenerators W A₀
        (Function.Embedding.refl _)
      A.jets.ordinaryEquationColumn = Equations.Jet.equations R row.chart.generators ∧
        A₀.jets.embedding = v.embedding ∧ A₀.jets.ordinary = row.chart.ordinary ∧
        A₀.jets.torusAndLie = row.chart.torusAndLie ∧
        A₀.jets.displacement = row.chart.displacement := by
  intro target rank omitEq hR A₀ A
  exact ⟨FactorialColumns.ordinary_refl A₀ W, rfl, rfl, rfl, rfl⟩

end SectionConjecture.LogBound.TorusSamples.Reserved
