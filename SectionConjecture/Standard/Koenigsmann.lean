import SectionConjecture.Curves.Pi1
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The birational section theorem over p-adic fields
-/

namespace SectionConjecture.Standard

open _root_.ValuationSubring

/-- **Standard result.** J. Koenigsmann, *On the ‘section conjecture’ in anabelian
geometry*, arXiv:math/0305226v1, Proposition 2.4(2), Definition 1.4 and Observation 1.3.
Over a finite extension of ℚ_p, every continuous section of the absolute Galois
group of a curve's function field is contained in the decomposition group of a
prolongation of a rational place. There is no genus condition.

Searched Mathlib, openai/math and the other pinned Lean dependencies for Koenigsmann
and the birational section theorem. The openai/math preprint uses this result in
Section 7 without a Lean proof. -/
theorem koenigsmann_birational_section (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (t : GK k F →ₜ* Gal(Ω F / F))
    (ht : ∀ g, res k F (t g) = g) :
    ∃ P : Place k F, P.IsRational ∧ ∃ W : ValuationSubring (Ω F), LiesOver k F W P ∧
      ∀ g, t g ∈ decompositionSubgroup F W := by
  sorry

end SectionConjecture.Standard
