import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Valuation.ValuationSubring
import SectionConjecture.Standard.PadicValuationCompletion
import SectionConjecture.Standard.PadicValuationRing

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
and `K` is its own core field (pp. 25–27). The completion is constructed in
`exists_padicCompletion`. -/
theorem exists_padic_completion_of_isAlgebraic (p : ℕ) [Fact p.Prime] {d : ℕ}
    (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {V : ValuationSubring K}
    (hV : IsPValuation p d V) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℚ_[p] F),
      FiniteDimensional ℚ_[p] F ∧ Module.finrank ℚ_[p] F = d ∧
        ∃ (W : ValuationSubring F) (i : K →+* F), IsPValuation p d W ∧ W.comap i = V := by
  have hpu := (finite_and_not_isUnit_of_natCard_eq Fact.out hV.pos hV.card_quotient).2
  obtain ⟨F, _, _, hF, hd, W, i, hW, hi⟩ := exists_padicCompletion_embedding V hV.pos
    hV.card_quotient fun _ hx ↦ exists_dvd_pow_of_isAlgebraic Fact.out V hpu hx
  exact ⟨F, _, _, hF, hd, W, i, ⟨charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective,
    hV.pos, hW⟩, hi⟩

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
  have hp := (Fact.out : p.Prime)
  have hp0 (E : Type) [Field E] [Algebra ℚ_[p] E] : (p : E) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap ℚ_[p] E)).2
      (show (p : ℚ_[p]) ≠ 0 by exact_mod_cast hp.ne_zero)
  obtain ⟨hWfin, hWu⟩ := finite_and_not_isUnit_of_natCard_eq hp hW.pos hW.card_quotient
  have hdF : d = Module.finrank ℚ_[p] F := by
    have h := natCard_quotient_eq_pow_finrank F W hWu
    rw [hW.card_quotient] at h
    exact Nat.pow_right_injective hp.two_le h
  refine ⟨hW, fun L _ _ _ W' _ hW' x ↦ ?_⟩
  obtain ⟨hfin', hu'⟩ := finite_and_not_isUnit_of_natCard_eq hp hW'.pos hW'.card_quotient
  -- `x` generates a finite extension `E` of `F` inside `L`, whose valuation ring `W' ∩ E` has
  -- `p`-rank `[E : ℚ_p]` and at most `d = [F : ℚ_p]`.
  let : Algebra ℚ_[p] L := ((algebraMap F L).comp (algebraMap ℚ_[p] F)).toAlgebra
  have : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq' rfl
  let E := IntermediateField.adjoin F {x}
  have : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans F E
  have : Finite ((W'.comap (algebraMap E L)) ⧸ Ideal.span {(p : W'.comap (algebraMap E L))}) :=
    finite_quotient_comap _ W' p (hp0 E)
  have hle := natCard_quotient_comap_le (algebraMap E L) W' p (hp0 E)
  rw [natCard_quotient_eq_pow_finrank E _ (not_isUnit_natCast_comap _ W' p hu'),
    hW'.card_quotient, Nat.pow_le_pow_iff_right hp.one_lt, ← Module.finrank_mul_finrank ℚ_[p] F E,
    ← hdF] at hle
  have h1 : Module.finrank F E = 1 :=
    le_antisymm (by nlinarith [hW.pos]) Module.finrank_pos
  have hx : x ∈ E := IntermediateField.mem_adjoin_simple_self F x
  rw [IntermediateField.finrank_eq_one_iff.1 h1] at hx
  exact IntermediateField.mem_bot.1 hx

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
