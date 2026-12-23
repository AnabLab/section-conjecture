import SectionConjecture.Curves.Pi1
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Valuative localization of sections over p-adic fields

For a smooth proper hyperbolic curve, a section fixes a valuation of the maximal
unramified extension above the p-adic valuation. We represent this valuation by any
prolongation to the algebraic closure. Only its restriction to the fixed field of
the inertia kernel is required to be invariant.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** Pop and Stix, *Arithmetic in the fundamental group of a
p-adic curve: On the p-adic section conjecture for curves*, arXiv:1111.1354v1,
Theorem 26 (p. 18), proper case. In the function field presentation, the valuation
contains the p-adic integers and has `p` in its maximal ideal. Section 5.1.2
identifies the fixed-point condition with containment in a decomposition group.

Searched Mathlib, openai/math and the other pinned Lean dependencies for Pop–Stix,
valuative localization and the p-adic section conjecture. The openai/math preprint
cites this theorem in Section 7 but does not formalize it. -/
theorem pop_stix_localization (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F) :
    ∃ W : ValuationSubring (Ω F),
      (∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W) ∧
      (p : Ω F)⁻¹ ∉ W ∧
      ∀ (g : GK k F) (σ : Gal(Ω F / F)), (σ : Pi1 k F) = s.toHom g →
        ∀ x ∈ IntermediateField.fixedField (inertiaKernel k F), σ x ∈ W ↔ x ∈ W := by
  sorry

end SectionConjecture.Standard
