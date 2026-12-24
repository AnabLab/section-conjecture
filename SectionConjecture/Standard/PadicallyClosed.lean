import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.ElementaryMaps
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

/-- **Standard result.** A subfield `K` of a p-adically closed field `L` of p-rank `d` that is
algebraically closed in `L` is p-adically closed of p-rank `d` for the induced valuation.
Prestel–Roquette, *Formally p-adic fields*, LNM 1050, Thm. 3.4, p. 38, proved from Lem. 3.5
(pp. 39–44).

Searched Mathlib, openai/math and the other pinned dependencies (TauCeti included) for
p-valuations, p-adically closed fields and Prestel–Roquette. This needs further decomposition. -/
theorem isPadicallyClosed_comap_of_algebraicClosure_eq_bot (p : ℕ) [Fact p.Prime] {d : ℕ}
    (K L : Type) [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}
    (hW : IsPadicallyClosed p d W) (hK : algebraicClosure K L = ⊥) :
    IsPadicallyClosed p d (W.comap (algebraMap K L)) := by
  sorry

/-- **Standard result.** The theory of p-adically closed fields of p-rank `d` is model complete
in the language of valued fields: an embedding of p-adically closed fields of p-rank `d` that
respects the valuations is elementary, in particular in the language of rings.
Prestel–Roquette, *Formally p-adic fields*, LNM 1050, Thm. 5.1, p. 86.

Searched Mathlib, openai/math and the other pinned dependencies (TauCeti included) for
p-adically closed fields, model completeness and Prestel–Roquette. This needs further
decomposition. -/
theorem exists_elementaryEmbedding_of_isPadicallyClosed (p : ℕ) [Fact p.Prime] {d : ℕ}
    (K L : Type) [Field K] [Field L] {V : ValuationSubring K} {W : ValuationSubring L}
    (hV : IsPadicallyClosed p d V) (hW : IsPadicallyClosed p d W) (i : K →+* L)
    (hi : W.comap i = V) : ∃ f : K ↪ₑ[Language.ring] L, ∀ a, f a = i a := by
  sorry

/-- **Standard result.** A p-valuation of p-rank `d` on an algebraic extension `K` of `ℚ`
embeds into a finite extension of `ℚ_p` of degree `d` with a p-valuation of p-rank `d`: the
completion of `K`. Prestel–Roquette, *Formally p-adic fields*, LNM 1050, Rem. 2.12,
pp. 31–32: the completion of the core field for the core valuation is a finite extension of
`ℚ_p` of degree `d`. Here the value group has rank one, so the coarse valuation is trivial
and `K` is its own core field (pp. 25–27).

Searched Mathlib, openai/math and the other pinned dependencies (TauCeti included) for
p-valuations, completions of discretely valued fields and Prestel–Roquette. This needs further
decomposition. -/
theorem exists_padic_completion_of_isAlgebraic (p : ℕ) [Fact p.Prime] {d : ℕ}
    (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {V : ValuationSubring K}
    (hV : IsPValuation p d V) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℚ_[p] F),
      FiniteDimensional ℚ_[p] F ∧ Module.finrank ℚ_[p] F = d ∧
        ∃ (W : ValuationSubring F) (i : K →+* F), IsPValuation p d W ∧ W.comap i = V := by
  sorry

/-- **Standard result.** Every p-valuation on a finite extension `F` of `ℚ_p` is p-adically
closed. Prestel–Roquette, *Formally p-adic fields*, LNM 1050: `F` is complete, hence
henselian, for its valuation ring, whose value group is `ℤ`, so that ring is p-adically closed
by Thm. 3.1 (p. 34); and it is the only p-valuation of `F` by Thm. 6.15 (p. 115).

Searched Mathlib, openai/math and the other pinned dependencies (TauCeti included) for
p-valuations, p-adically closed fields and Prestel–Roquette. This needs further
decomposition. -/
theorem isPadicallyClosed_of_finiteDimensional (p : ℕ) [Fact p.Prime] {d : ℕ}
    (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    {W : ValuationSubring F} (hW : IsPValuation p d W) : IsPadicallyClosed p d W := by
  sorry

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
  have := hV.1.charZero
  let K₀ := algebraicClosure ℚ K
  have h₀ := isPadicallyClosed_comap_of_algebraicClosure_eq_bot p K₀ K hV
    (algebraicClosure.algebraicClosure_eq_bot ℚ K)
  obtain ⟨g, -⟩ := exists_elementaryEmbedding_of_isPadicallyClosed p K₀ K h₀ hV _ rfl
  obtain ⟨F, _, _, hF, hd, W, i, hW, hi⟩ := exists_padic_completion_of_isAlgebraic p K₀ h₀.1
  obtain ⟨f, -⟩ := exists_elementaryEmbedding_of_isPadicallyClosed p K₀ F h₀
    (isPadicallyClosed_of_finiteDimensional p F hW) i hi
  exact ⟨F, _, _, hF, hd, g.elementarilyEquivalent.symm.trans f.elementarilyEquivalent⟩

end SectionConjecture.Standard
