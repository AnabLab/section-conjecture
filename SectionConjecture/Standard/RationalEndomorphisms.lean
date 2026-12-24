import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.LogBound.Projection.Recovery

/-!
# Semisimplicity of the rational endomorphism algebra

Poincaré's complete reducibility theorem, in the form that `End⁰(G) = ℚ ⊗ End(G)` is a
semisimple `ℚ`-algebra.
-/

open SAV
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- **Standard result.** For an abelian variety `G` over an algebraically closed field `k` of
characteristic zero, `End⁰(G) = ℚ ⊗ End(G)` is a semisimple `ℚ`-algebra. Mumford, *Abelian
Varieties*, §19, from Theorem 1 (Poincaré complete reducibility): `G` is isogenous to
`∏ Gᵢ^{nᵢ}` with `Gᵢ` simple and pairwise non-isogenous, so `End⁰(G) ≅ ∏ M_{nᵢ}(End⁰(Gᵢ))`
with each `End⁰(Gᵢ)` a division algebra. Here `End(G)` is `LogBound.Projection.ring G k`, the
represented endomorphisms of the geometric points: since `k` is algebraically closed and `G` is
reduced, a morphism `G → G` is determined by its action on `G(k)`.

Searched for a Lean proof in Mathlib, TauCeti, openai/math and this project: none of them has
Poincaré reducibility or semisimplicity of `End⁰`. The semisimplicity results in
`LogBound/Projection` and `Standard/Faltings.lean` come from Faltings' theorem over number
fields and do not apply over `k`. -/
theorem isSemisimpleRing_rationalEnd {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (G : AbVar k) : IsSemisimpleRing (ℚ ⊗[ℤ] LogBound.Projection.ring G k) := by
  sorry

end SectionConjecture.Standard
