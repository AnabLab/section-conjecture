import SectionConjecture.Inputs.Classical
import SectionConjecture.Inputs.OpenAI
import SectionConjecture.LogBound.Extension.Choice
import SectionConjecture.LogBound.Fibres.Window
import SectionConjecture.LogBound.Realization.Measured

/-!
# The joint finite calculations for a fixed projected chart

The projected universal extension, the chart and the coordinates
used for approximation are fixed. The window still precedes both
jet orders, the time and the accuracy.
-/

open SAV

namespace SectionConjecture.LogBound.Counterexample

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y}

/-- **Large, needs further decomposition.** Sections 12–14, Lemma
17.1 (`lem:table`), Theorem 19.1 (`thm:pair5`), §§18–23 and
Appendices A–C. Supply the survey with its fixed-depth row means,
the labelled columns with their jet tests, and both comparisons at
each fixed precision before the unit choices. Here C₁ bounds the
doubling exponent of §12 and the two natural numbers after d,R
bound the number of levels and the digit orders.

For fixed input data, §§16–17 and 23.1 fix the unreplicated
columns at d,R. Lemma 12.2 (`lem:equations`) bounds the equation
list. The coefficient polynomials have degree below R and the
output has degree below 2R−1. The slots of §21 that depend on
time and accuracy are ancillary. The width and the column counts
for `Realization.Bands.exponent` refer to the original registers.

The estimates must concern the same choices. Separate existence
claims for the ranks and the two comparisons would let the weights,
marked points or the arc vary between them. The estimate (21.1)
uses fixed preparation data on every subsequence as in erratum A-1.
The unit-grid interpolation is proved separately. -/
theorem joint (c : x.Coordinates) (oai : OpenAIInputs) (ci : ClassicalInputs)
    (o : x.Original) (b : c.Prepared o.I.u) (f : b.Fixed)
    (l : o.Charts f.π.toProjector) (ha : m ≤ f.π.a)
    (hT : ∀ (T : IntermediateField k (PadicAlgCl p)) (extra : Fin f.π.a → PadicAlgCl p),
      (∀ v ∈ T, IsAlgebraic (IntermediateField.adjoin
        (IntermediateField.adjoin k (Set.range c.tuple)) (Set.range extra)) v) →
        Algebra.trdeg k T < ((2 * f.π.a : ℕ) : Cardinal)) :
    ∃ C₁ : ℕ, ∀ r : Coordinates.Prepared.Stages f C₁, r.Affine →
      ∀ d R : ℕ, 0 < d → d < R → ∃ m₀ N : ℕ, ∀ t : ℕ, 1 ≤ t →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          Nonempty (Realization.Preparation p r.window.toBand r.round
            (2 * f.π.a) d R t m₀ N δ) := by
  sorry

end SectionConjecture.LogBound.Counterexample
