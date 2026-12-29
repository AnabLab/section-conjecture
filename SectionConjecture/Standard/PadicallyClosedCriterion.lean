import SectionConjecture.Standard.HenselianDescent
import SectionConjecture.Standard.HenselianExtension
import SectionConjecture.Standard.HenselianModelComplete
import SectionConjecture.Standard.PadicallyClosedDefs
import SectionConjecture.Standard.PadicValueGroup

/-!
# The henselian criterion for p-adically closed fields

An extension `W` of a p-valuation `V` has the same p-rank exactly when `W = V + p W`
(`PadicRankExtension.lean`). A p-adically closed field is henselian (`HenselianDescent.lean`) with
a `ℤ`-group as value group (`PadicValueGroup.lean`): otherwise adjoining a root of a polynomial
with a simple root modulo `𝔪_V`, or an `ℓ`-th root, gives a proper extension of the same p-rank.
Conversely such a field has no proper algebraic extension of the same p-rank
(`HenselianExtension.lean`).
-/

namespace SectionConjecture.Standard

/-- **Standard result.** A p-valued field of p-rank `d` is p-adically closed exactly when it is
henselian and its value group is a `ℤ`-group. Prestel–Roquette, *Formally p-adic fields*,
Lecture Notes in Math. 1050 (1984), Thm. 3.1, p. 34; `ℤ`-groups as on p. 85.

Searched Mathlib, openai/math and the other pinned dependencies (TauCeti included) for
p-adically closed fields, p-valuations and Prestel–Roquette. -/
theorem isPadicallyClosed_iff (p : ℕ) [Fact p.Prime] {d : ℕ} {K : Type} [Field K]
    {V : ValuationSubring K} (hV : IsPValuation p d V) :
    IsPadicallyClosed p d V ↔ HenselianLocalRing V ∧ IsPresburgerGroup V.ValueGroupˣ := by
  have hp := (Fact.out : p.Prime)
  refine ⟨fun h ↦ ⟨h.henselianLocalRing hp, h.isPresburgerGroup hp⟩, fun ⟨_, hZ⟩ ↦ ⟨hV, ?_⟩⟩
  intro L _ _ _ W hVW hW
  exact surjective_algebraMap_of_henselian_of_isAlgebraic hp hV hW hVW hZ

end SectionConjecture.Standard
