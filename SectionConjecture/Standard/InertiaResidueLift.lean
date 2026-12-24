import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# Lifting automorphisms of residue fields to inertia

For an intermediate field `E` of `L/K`, an element of the decomposition group of a valuation
ring `W` of `L` that acts trivially on the residue field of `W ∩ E` agrees with an element
of the inertia group of `W` up to an automorphism fixing `E`.
-/

namespace SectionConjecture.Standard

open ValuationSubring

/-- **Standard result.** Let `L` be an algebraic closure of a field `K` of characteristic
zero, `E` an intermediate field, and `W` a valuation ring of `L`. The decomposition group of
`W` in `Gal(L/E)` maps onto the automorphisms of the residue field `κ(W)` over `κ(W ∩ E)`
(N. Bourbaki, *Commutative Algebra*, Chapter V, §2, no. 2, Theorem 2 and no. 3,
Proposition 6, for the integral closure of `W ∩ E` in `L`, localized at the centre of `W`).
So an element `τ` of the decomposition group of `W` over `K` that acts trivially on
`κ(W ∩ E)` is `τ' ρ` with `τ'` in the inertia group of `W` and `ρ ∈ Gal(L/E)`.

Searched Mathlib, openai/math and the other pinned dependencies. Mathlib's
`Ideal.Quotient.stabilizerHom_surjective_of_profinite` is the surjectivity for an integral
extension `B/A` with `A = B^G`, stated for prime ideals of `B`; the statement for valuation
rings of `L` is not there. -/
theorem exists_mem_inertiaSubgroup_inv_mul_mem_fixingSubgroup {K L : Type} [Field K]
    [CharZero K] [Field L] [Algebra K L] [IsAlgClosure K L] (E : IntermediateField K L)
    (W : ValuationSubring L) (τ : L ≃ₐ[K] L) (hτ : τ ∈ decompositionSubgroup K W)
    (h : ∀ x ∈ E, x ∈ W → τ x - x ∈ W.nonunits) :
    ∃ τ' ∈ inertiaSubgroup K W, τ⁻¹ * (τ' : L ≃ₐ[K] L) ∈ E.fixingSubgroup := by
  sorry

end SectionConjecture.Standard
