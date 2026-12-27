import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# p-valuations and p-adically closed fields: definitions

The definitions of Prestel–Roquette, *Formally p-adic fields*, Lecture Notes in Math. 1050 (1984),
p. 13 and p. 33. The theorems are in `PadicallyClosed.lean` and `PadicallyClosedCriterion.lean`.
-/

namespace SectionConjecture.Standard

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

end SectionConjecture.Standard
