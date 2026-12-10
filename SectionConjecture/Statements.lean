module

public import SectionConjecture.Definitions

/-! The two conjectures over fields finitely generated over ℚ. Both declarations are
propositions; neither asserts that a proof exists in this project. -/
@[expose] public section

namespace SectionConjecture
universe u

/-- Every birational section has a rational center on the complete curve. -/
def BirationalSectionConjecture : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K],
    FinitelyGeneratedOverQ k → CurveField k K →
    ∀ s : G k →ₜ* G K, (∀ g, restriction k K (s g) = g) →
      ∃ W : PlaceAbove K, RationalPlace k (below W) ∧ ∀ g, Preserves W (s g)

/-- Ordinary sections on a hyperbolic open curve are geometric or cuspidal. -/
def EtaleSectionConjecture : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K],
    FinitelyGeneratedOverQ k → CurveField k K →
    ∀ boundary : Finset (ValuationSubring K),
    (∀ V ∈ boundary, IsPlace k V) →
    let N := unramifiedKernel k boundary
    let q := QuotientGroup.mk' N
    -- Over characteristic zero, hyperbolicity is equivalent to nonabelian geometric π₁.
    (∃ a b : G K, restriction k K a = 1 ∧ restriction k K b = 1 ∧
      q (a * b) ≠ q (b * a)) →
    ∀ s : G k →ₜ* (G K ⧸ N),
      (∀ g : G K, ∀ h : G k, q g = s h → restriction k K g = h) →
      ∃ W : PlaceAbove K, RationalPlace k (below W) ∧
        ∀ h : G k, ∃ g : G K, Preserves W g ∧ q g = s h

end SectionConjecture
