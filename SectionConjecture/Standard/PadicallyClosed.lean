import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# p-adically closed fields

Prestel–Roquette, *Formally p-adic fields*, Lecture Notes in Math. 1050 (1984): p-valuations of
p-rank `d` (p. 13) and p-adically closed fields (p. 33). This is also the definition in
J. Koenigsmann, *On the ‘section conjecture’ in anabelian geometry*, arXiv:math/0305226v1, §2,
p. 8, where `♯(O/pO) = n` with `n > 1` is `n = p ^ d` with `d ≥ 1`.
-/

namespace SectionConjecture.Standard

open FirstOrder
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- A p-valuation of p-rank `d` (Prestel–Roquette p. 13): `K` has characteristic `0`, and
`V / pV` has `p ^ d` elements with `d ≥ 1`. This forces the residue characteristic to be `p`. -/
structure IsPValuation (p d : ℕ) {K : Type*} [Field K] (V : ValuationSubring K) : Prop where
  charZero : CharZero K
  pos : 0 < d
  card_quotient : Nat.card (V ⧸ Ideal.span {(p : V)}) = p ^ d

/-- A p-adically closed field of p-rank `d` (Prestel–Roquette p. 33): `V` is a p-valuation of
p-rank `d`, and no proper algebraic extension carries a p-valuation of p-rank `d` extending
`V`. -/
def IsPadicallyClosed (p d : ℕ) {K : Type} [Field K] (V : ValuationSubring K) : Prop :=
  IsPValuation p d V ∧
    ∀ (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (W : ValuationSubring L),
      W.comap (algebraMap K L) = V → IsPValuation p d W → Function.Surjective (algebraMap K L)

/-- **Standard result.** Every p-adically closed field of p-rank `d` is elementarily equivalent,
in the language of rings, to a finite extension of `ℚ_p` of degree `d`. Prestel–Roquette,
*Formally p-adic fields*, LNM 1050, §5: the relative algebraic closure `K₀` of `ℚ` in `K` is
p-adically closed of p-rank `d` (Thm. 3.4) and elementary in `K` and in its completion, a
finite extension of `ℚ_p` of degree `d` (Thm. 5.1 and the proof of Thm. 5.2, pp. 86–88). This
is J. Koenigsmann, arXiv:math/0305226v1, Fact 2.1 (1) ⇒ (3), p. 8.

Searched Mathlib, openai/math and the other pinned dependencies for p-adically closed fields,
Prestel–Roquette and Ax–Kochen–Ershov. This needs further decomposition. -/
theorem exists_padic_model_of_isPadicallyClosed (p : ℕ) [Fact p.Prime] {d : ℕ} {K : Type}
    [Field K] {V : ValuationSubring K} (hV : IsPadicallyClosed p d V) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ_[p] L),
      FiniteDimensional ℚ_[p] L ∧ Module.finrank ℚ_[p] L = d ∧ (K ≅[Language.ring] L) := by
  sorry

end SectionConjecture.Standard
