import SectionConjecture.Foundations.FundamentalInequality
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# Unramified subextensions lie in the inertia field

Let `O` be a discrete valuation ring of a field `K`, `Ω` a normal algebraic extension of `K` and
`W` a valuation subring of `Ω`. A subextension `L` of `Ω / K` on which `W` is unramified over `O`
(no new values, separable residue extension) is fixed by the inertia group of `W`
(`fieldRange_le_fixedField_inertia_of_unramified`).

It is the input of `Standard.hasGoodReduction_of_unramified`
(`Standard/GoodReductionUnramified.lean`): there `L` is an unramified algebraic extension `T` of
`E`, and `Standard.hasGoodReduction_of_baseChange_le_fixedField` descends good reduction from `T`
to `E`.
-/

namespace SectionConjecture.Standard

open IsLocalRing

/-- **Standard result.** (Unramified subextensions lie in the inertia field.) Let `O` be a
discrete valuation ring of a field `K`, `Ω` a normal algebraic extension of `K`, `W` a valuation
subring of `Ω` and `K ⊆ L ⊆ Ω` a tower of fields, with `O_L = W ∩ L` lying over `O`. Suppose
that `O_L` is unramified over `O`: every value of `O_L` on `L^×` is a value on `K^×`, and the
residue field of `O_L` is separable over that of `O`. Then the inertia group of `W` over `K` (the
automorphisms of `Ω / K` that preserve `W` and act trivially on its residue field) fixes `L`.

J.-P. Serre, *Local Fields*, Springer GTM 67, 1979, Chapter I, §7, p. 22: Proposition 21 a)
(for a finite Galois extension `M / K` of the fraction field of a Dedekind domain and a prime `𝔓`
of `M`, the inertia group `T` has order `e · p^s`, where `p^s` is the inseparable degree of the
residue extension) and Proposition 22 a) (`T(M / F) = T(M / K) ∩ G(M / F)` for `K ⊆ F ⊆ M`).
For `x ∈ L`, some `y = x^{p^n}` (`p` the characteristic exponent) is separable over `K`. Let `M`
be the normal closure of `F = K(y)` in `Ω` and `𝔓` the centre of `W` on the integral closure of
`O` in `M`. An element of the inertia group of `W` restricts to `T(M / K)`. As `𝔓 ∩ F` is
unramified over `O`, the ramification index and the inseparable residue degree of `𝔓` over `F`
are those over `K`, so `T(M / F)` and `T(M / K)` have the same order and are equal. Hence
inertia fixes `y`, and so `x`. Over a complete `O` this is the statement that every unramified
subextension lies in the maximal unramified one (Serre, Chapter III, §5, Theorem 3 and
Corollary 3, pp. 54–55). `O` need not be henselian, but it must be discrete: over a henselian
valuation ring of rank one that is not discrete, a separable immediate extension of degree `p`
(a defect extension) is unramified in this sense, and its inertia group is its Galois group.

Searched Mathlib, TauCeti, openai/math and this project. Mathlib has the decomposition and
inertia subgroups of a valuation subring, and inertia fields of finite Galois extensions
(`IsInertiaField`). TauCeti has Proposition 21 a) for finite Galois extensions of Dedekind
domains (`Ideal.card_inertia_eq_ramificationIdx_mul_finInsepDegree`,
`TauCeti.IsInertiaField.finrank_eq_ramificationIdx_mul_finInsepDegree`), and the statement for
finite separable subextensions of an algebraic closure of a nonarchimedean local field, with its
own inertia subgroup (`TauCeti.inertiaSubgroup_le_fixingSubgroup_iff`). openai/math has it for
intermediate fields of `\bar{ℚ}_p / ℚ_p` (`UnramNorm.le_unram`). This project has the converse
for function fields (`ramIndex_eq_one_of_le_fixedField_inertiaKernel`) and the unramifiedness of
the inertia field (`Standard.isDiscreteValuationRing_inertiaField`). None has the passage from a
valuation subring of an infinite normal extension to finite Galois extensions of Dedekind
domains, nor the statement for a discrete valuation ring.
This needs further decomposition. -/
theorem fieldRange_le_fixedField_inertia_of_unramified {K L Ω : Type*} [Field K] [Field L]
    [Field Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [Normal K Ω]
    {O : ValuationSubring K} [IsDiscreteValuationRing O] {OL : ValuationSubring L}
    (hO : OL.comap (algebraMap K L) = O)
    (hval : ∀ x : L, x ≠ 0 → ∃ c : K, OL.valuation x = OL.valuation (algebraMap K L c))
    (hsep : letI := FundamentalInequality.residueAlgebra hO
      Algebra.IsSeparable (ResidueField O) (ResidueField OL))
    (W : ValuationSubring Ω) (hW : W.comap (algebraMap L Ω) = OL) :
    (IsScalarTower.toAlgHom K L Ω).fieldRange ≤
      IntermediateField.fixedField
        ((W.inertiaSubgroup K).map (W.decompositionSubgroup K).subtype) := by
  sorry

end SectionConjecture.Standard
