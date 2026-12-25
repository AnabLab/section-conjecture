import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import SectionConjecture.Standard.EtaleLocalization

/-!
# Étale extensions of valuation rings

If `A` is a valuation ring and `A → B` is étale, the localization of `B` at a prime over the
maximal ideal of `A` is a valuation ring with the same value group as `A` (Stacks, Tag 0ASJ).

Step D4 of the plan for Lemma 4.1 (#1012) uses this to extend the valuations of the draft's §3
along the finite étale `𝒴_n → 𝒳`: together with the maximality of valuation subrings under
domination (`ValuationSubring.isMax_toLocalSubring`), it says that every valuation subring of `L`
over `A` is such a localization.
-/

namespace SectionConjecture.Standard

open IsLocalRing

/-- **Standard result.** The Stacks Project, Lemma 15.125.5 (Tag 0ASJ): let `A` be a valuation
ring, `A → B` an étale ring map and `q` a prime of `B` lying over the maximal ideal of `A`. Then
`A ⊂ B_q` is an extension of valuation rings (Tag 0ASG: both are valuation rings, and `A → B_q`
is injective and local) which is weakly unramified: the induced map of value groups
`Γ_A → Γ_{B_q}` is bijective.

In the form below: `B_q` is a domain and a valuation ring, `A → B_q` is injective (it is local
since `q` lies over the maximal ideal), and every nonzero element of `B_q` is a unit of `B_q`
times the image of an element of `A`, which is the surjectivity of `Γ_A → Γ_{B_q}`.

Searched Mathlib, TauCeti and openai/math: Mathlib has valuation rings, étale algebras and the
maximality of valuation subrings under domination, but nothing on étale extensions of valuation
rings, and none of the three has Prüfer domains.

Proof: from `EtaleLocalization.exists_eq_unit_mul_of_etale`. -/
theorem valuationRing_localization_of_etale {A B : Type*} [CommRing A] [IsDomain A]
    [ValuationRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B] (q : Ideal B) [q.IsPrime]
    (hq : q.comap (algebraMap A B) = maximalIdeal A) :
    ∃ _ : IsDomain (Localization.AtPrime q), ValuationRing (Localization.AtPrime q) ∧
      Function.Injective (algebraMap A (Localization.AtPrime q)) ∧
      ∀ y : Localization.AtPrime q, y ≠ 0 →
        ∃ (a : A) (u : (Localization.AtPrime q)ˣ), y = u * algebraMap A _ a := by
  have h := fun y (hy : y ≠ 0) ↦ EtaleLocalization.exists_eq_unit_mul_of_etale q hq hy
  have := (OAI.NumberTheory.Transcendence.Shared.normal_stalk_of_smooth A q).1
  exact ⟨this, EtaleLocalization.valuationRing_of_forall_exists_eq_unit_mul h,
    EtaleLocalization.algebraMap_injective q, h⟩

end SectionConjecture.Standard
