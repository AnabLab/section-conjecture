import SectionConjecture.LogBound.PhaseTests.Averages

/-!
# Uniform cost of the complex working event

Proposition 12.1 (`prop:two`), (12.4) and §23.8.
In real period coordinates the alternatives run through the
whole translated grid, regardless of the basis used for their
labels. The event can therefore be priced before choosing a
complex embedding.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open scoped Classical

/-- A half-open period box with one corner at zero. Its side can
be fixed inside any given neighborhood of zero. -/
def box (q : ℕ) {h : ℕ} (x : UnitAddTorus (Fin h)) : Prop :=
  ∀ j, ∃ z : ℝ, z ∈ Set.Ico 0 (1 / ((q : ℝ) + 1)) ∧ (z : AddCircle (1 : ℝ)) = x j

/-- Upper bound for conditioning on the complex working event.
It does not depend on the division degree. -/
def boxCost (h q : ℕ) : ℝ := (2 * ((q : ℝ) + 1)) ^ h

/-- At one embedding the entire list of alternatives is a
translated grid. Its indexing need not respect any marking. -/
def Grid {I : Type} {h : ℕ} (D : ℕ) (x : I → UnitAddTorus (Fin h)) : Prop :=
  ∃ (a : UnitAddTorus (Fin h)) (e : I ≃ (Fin h → Fin D)), ∀ i j,
    x i j = a j + (((e i j).val / (D : ℝ) : ℝ) : AddCircle (1 : ℝ))

/-- Proposition 12.1 (`prop:two`), paragraph after (12.4).
Count the good alternatives at **every** translate. Each coordinate
has at least ⌊D/(q+1)⌋ choices in the half-open box, including for
a box that wraps around the end of the coordinate interval.
Multiply the counts and use the lower bound on D. -/
theorem box_count {h q D : ℕ} {I : Type} [Fintype I]
    {x : I → UnitAddTorus (Fin h)} (hx : Grid D x) (hd : 2 * (q + 1) ≤ D) :
    (Fintype.card I : ℝ) ≤ boxCost h q * Nat.card {i // box q (x i)} := by
  sorry

end
end SectionConjecture.LogBound.JointPlan
