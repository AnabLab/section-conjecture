import Mathlib.LinearAlgebra.Trace
import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.LogBound.Projection.Recovery

/-!
# Positivity of the Rosati involution

A polarization of an abelian variety `G` gives an involution `f ↦ f†` of
`End⁰(G) = ℚ ⊗ End(G)`, the Rosati involution, and `(f, g) ↦ Tr (f g†)` is positive definite.
-/

open SAV
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- **Standard result.** Positivity of the Rosati involution: for an abelian variety `G` over an
algebraically closed field `k`, the algebra `End⁰(G) = ℚ ⊗ End(G)` has a positive involution,
a `ℚ`-linear anti-automorphism `σ` of order two with `Tr (x σ(x)) > 0` for `x ≠ 0`. Mumford,
*Abelian Varieties*, §21, Theorem 1 (with §20 for the Rosati involution
`f† = λ⁻¹ ∘ f^∨ ∘ λ` of a polarization `λ`); Milne, *Abelian Varieties*, Chapter I,
Theorem 14.3; Edixhoven–van der Geer–Moonen, *Abelian Varieties*, (12.23) and Theorem
12.26 (ii).

The books use the trace on `V_ℓ G`; here `Tr` is the trace of the left regular representation
of `End⁰(G)` on itself. The two positivity conditions agree: `σ` preserves each simple factor
of the semisimple algebra `End⁰(G)` (if it exchanged two, `x σ(x) = 0` for `x` in one of them),
and on a simple factor both traces are positive multiples of the reduced trace
(Edixhoven–van der Geer–Moonen, (12.17)–(12.18); Milne, Chapter I, Proposition 10.23).
Here `End(G)` is `LogBound.Projection.ring G k`, the represented endomorphisms of the
geometric points, as in `isSemisimpleRing_rationalEnd`.

Searched for a Lean proof in Mathlib, TauCeti, openai/math and this project: openai/math has
Rosati conditions for PEL data (`AbelianModuli.ReferenceFamily.ActionData.RosatiConjugation`)
but no positivity theorem for the endomorphism algebra of an abelian variety, and nothing on
`SAV.AbVar`. -/
theorem exists_positive_involution {k : Type} [Field k] [IsAlgClosed k] (G : AbVar k) :
    ∃ σ : ℚ ⊗[ℤ] LogBound.Projection.ring G k →ₗ[ℚ] ℚ ⊗[ℤ] LogBound.Projection.ring G k,
      (∀ x y, σ (x * y) = σ y * σ x) ∧ (∀ x, σ (σ x) = x) ∧
      ∀ x, x ≠ 0 → 0 < LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ (x * σ x)) := by
  sorry

end SectionConjecture.Standard
