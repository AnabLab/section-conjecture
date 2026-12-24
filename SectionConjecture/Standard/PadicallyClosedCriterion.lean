import SectionConjecture.Standard.HenselianModelComplete
import SectionConjecture.Standard.PadicallyClosed

/-!
# The henselian criterion for p-adically closed fields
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
  sorry

end SectionConjecture.Standard
