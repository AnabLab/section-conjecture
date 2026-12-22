import SectionConjecture.Inputs.Classical
import SectionConjecture.LogBound.Height.Combine

/-!
# Two height estimates on the arithmetic graph

Each estimate is uniform along the chosen sequence, for a fixed
projection and a fixed finite list of endomorphisms. The numerical
combination uses a sum of lengths, so no common polarization or
common choice of resolution is required in the two statements.
-/

open Filter SAV

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open AV Kummer Kummer.Two FixedField
open SectionConjecture.LogBound.Projection (Form integral)

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]

/-- **Open.** Proposition 11.1 (`prop:kummer2`), (11.2)
`eq:qform6`, geometric term. On a resolution of the graph of
dimension r the intersection of the pullback of the polarization
with r−1 hyperplanes has square root at least one on nonconstant
maps. For fixed endomorphisms evaluated on the projected point,
the upper bound must be subpower in the scale. -/
theorem geometric_weight (ci : ClassicalInputs) (π : Projector G p) :
    d.Weight π (fun _ => True) (Constant π) := by
  sorry

/-- **Open.** Proposition 11.1 (`prop:kummer2`), (11.2)
`eq:qform6`, arithmetic term. Take the square root of the
canonical height after specialization at a lift of the low-height
point. Normalize by Masser's lower bound for nontorsion constants.
A degree bound is needed only on the field of constants. -/
theorem arithmetic_weight (ci : ClassicalInputs) (π : Projector G p) :
    d.Weight π (Constant π) Kummer.torsion := by
  sorry

theorem heights (ci : ClassicalInputs) : d.Heights :=
  d.heights_of_each fun π => d.height_at_of_weights ci.logarithm.integral π
    (d.geometric_weight ci π) (d.arithmetic_weight ci π)

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
