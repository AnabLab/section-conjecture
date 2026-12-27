import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Curves.Places
import SectionConjecture.Standard.BrauerLocalCocycle

/-!
# Brauer classes of a p-adic curve that vanish at all closed points are constant

Let `K` be the function field of a smooth proper geometrically integral curve `X` over a finite
extension `k` of `ℚ_p`. By Tsen's theorem and Tate's local duality for the Jacobian, a class of
`Br(K)` that is trivial at every closed point of `X` comes from `Br(k)`
(`exists_constant_of_hasTrivialCocycleAt`).
-/

open TauCeti TauCeti.BrauerGroup
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- **A class that is trivial at every closed point is constant.** Let `X` be a smooth proper
geometrically integral curve over a finite extension `k` of `ℚ_p`, with function field `K`, and let
`A` be a central simple `K`-algebra. Suppose that for every finite Galois extension `E/K` that
splits `A` and every closed point `x` of `X`, with local ring `O`, the class of `A` is given by a
two-cocycle of `E/K` with values `≡ 1` modulo the maximal ideals over `x`. Then the class of `A` is
the image of a class of `Br(k)`: there is a central simple `k`-algebra `C` such that `A` and `K ⊗ C`
are Brauer equivalent.

This is the main step for the injectivity in S. Lichtenbaum, *Duality theorems for curves over
p-adic fields*, Invent. Math. 7 (1969), 120–136, §5, Theorem 4, the duality between `Br(X)` and
`Pic(X)`: a class of `Br(X)` that is orthogonal to `Pic(X)` is constant. The duality used is that of
J. Tate, *WC-groups over p-adic fields*, Séminaire Bourbaki 156 (1957/58); see J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., Corollary I.3.4.

The statement is true: a cocycle with values `≡ 1` over `x` becomes trivial over the completion at
`x`, as the group of units `≡ 1` of a complete discrete valuation ring of residue characteristic
zero is uniquely divisible. So the class of `A` lies in `Br(X)` and vanishes at every closed point.

**Outline of a proof.** Let `K̄/k` be an algebraic closure and `G` its Galois group.
1. By Tsen's theorem the class of `A` is given by a cocycle `c` with values in the functions on
   `X_{K̄}`, inflated from a finite extension `k'/k` of the constants
   (`HasseNorm.exists_splitBy_constantCompositum`).
2. The divisor of `c` is a two-cocycle with values in `Div(X_{K̄})`. By the hypothesis for the
   compositum `E = K k'`, it is the coboundary of divisors `D_σ`. Their degrees are a cocycle with
   values in `ℤ`, so they are zero, and the classes `[D_σ]` are a cocycle of `G` in `Pic⁰(X_{K̄})`.
3. As this group is divisible and its `H¹` is torsion, one can replace `D_σ` by `D_σ + σ Y - Y` for
   a divisor `Y` of degree zero such that then `n [D_σ] = 0` for some `n > 0`.
4. For a divisor `F` of degree zero on `X`, the cup product of `[D_σ]` and the Kummer cocycle of `F`
   under the Weil pairing is the value of the class at `F`, up to sign. This is the variant of
   `IsObstruction.isUnitCoboundary_cup` for a cocycle that is not of the form `[σ D - D]`. By the
   hypothesis, the value is zero.
5. So the character of the group of invariant classes of degree zero that `[D_σ]` defines factors
   through the Brauer obstruction (`IsObstruction.exists_invariant`), and is an integral multiple
   `m` of it. The obstruction is the pairing with `[σ D₁ - D₁]` for a divisor `D₁` of degree one, by
   `IsObstruction.isUnitCoboundary_cup`.
6. By Tate's duality (`mem_of_forall_isUnitCoboundary_cup`) `[D_σ] - m [σ D₁ - D₁]` is a coboundary
   in `Pic⁰(X_{K̄})`. So one can change `c` by a coboundary such that its divisor is zero. Then `c`
   has values in `K̄ˣ`, and is the cocycle of a central simple `k`-algebra.

This needs further decomposition. The lemmas named are in `Standard/HasseNormFunctionField/`,
`Standard/ObstructionCup.lean`, `Standard/BrauerObstruction.lean` and
`Standard/IsotropicCocycles.lean`. -/
theorem exists_constant_of_hasTrivialCocycleAt (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (K : Type) [Field K] [Algebra k K]
    (hK : IsCurveFunctionField k K) (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A]
    [Algebra.IsCentral K A] [IsSimpleRing A]
    (h : ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E],
      TauCeti.Algebra.IsSplittingField K A E →
        ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → O ≠ ⊤ →
          HasTrivialCocycleAt O E (mk (CSA.of K A))) :
    ∃ (C : Type) (_ : Ring C) (_ : Algebra k C) (_ : FiniteDimensional k C)
      (_ : Algebra.IsCentral k C) (_ : IsSimpleRing C),
      mk (CSA.of K (K ⊗[k] C)) = mk (CSA.of K A) := by
  sorry

end SectionConjecture.Standard
