import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Discrete valuation rings dominating a noetherian local domain

A noetherian local domain that is not a field is dominated by a discrete valuation ring with the
same fraction field (`Standard.exists_isDiscreteValuationRing_dominates`, Stacks, Tag 00PH). It is
the algebraic input of the valuative criterion of separatedness with discrete valuation rings,
`Standard.isSeparated_of_valuativeCriterion_dvr`.
-/

namespace SectionConjecture.Standard

universe u v

/-- **Standard result.** **A noetherian local domain is dominated by a discrete valuation ring with
the same fraction field.** Let `R` be a noetherian local domain with fraction field `K` which is not
a field. Then there is a discrete valuation ring `A` with `R ⊆ A ⊆ K` and fraction field `K` which
dominates `R`, that is, `𝔪_A ∩ R = 𝔪_R`. Here `A` is a valuation subring of `K`, so its fraction
field is `K`, and domination is Mathlib's order on the local subrings of `K` (`LocalSubring.le_def`,
Stacks, Tag 00I9).

The Stacks Project, Tag 00PH (Lemma 10.119.13, the case `L = K`); A. Grothendieck, J. Dieudonné,
EGA II, Proposition 7.1.7; R. Hartshorne, *Algebraic Geometry*, Exercise II.4.11(a).

Proof in the literature (Stacks). By Tag 00P8 (Lemma 10.119.1), a blow-up chart `R[𝔪/x]`, localized
at a minimal prime over `x`, is a one-dimensional noetherian local domain `R'` with `R ⊆ R' ⊆ K`
dominating `R`. The integral closure of `R'` in `K` is noetherian by Krull–Akizuki (Tag 00PG), so
its localization at a maximal ideal over `𝔪_{R'}` (Tag 00GQ) is a discrete valuation ring
(Tag 00PD), and it dominates `R`.

Searched Mathlib, TauCeti and openai/math: Mathlib has domination by some valuation ring
(`LocalSubring.exists_le_valuationSubring`, Stacks 00IA) but not by a discrete one; TauCeti has
Krull–Akizuki (`TauCeti.IsIntegralClosure.isNoetherianRing`); none of them has this statement.

This needs further decomposition. -/
theorem exists_isDiscreteValuationRing_dominates (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] (hR : ¬IsField R) (K : Type v) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    ∃ A : ValuationSubring K, IsDiscreteValuationRing A ∧
      LocalSubring.range (algebraMap R K) ≤ A.toLocalSubring := by
  sorry

end SectionConjecture.Standard
