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

This is the step of the proof of S. Lichtenbaum, *Duality theorems for curves over p-adic fields*,
Invent. Math. 7 (1969), 120–136, §5, Theorem 4, that uses the duality with the Jacobian: a class of
`Br(X)` that is orthogonal to the divisor classes of degree zero on `X` is constant. (A class that
is orthogonal to all of `Pic(X)` is then zero, by `isSplittingField_of_forall_index_dvd_degree`.)
The duality used is that of J. Tate, *WC-groups over p-adic fields*, Séminaire Bourbaki 156
(1957/58); see J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Corollary I.3.4.

**The statement is true.** A cocycle with values `≡ 1` over `x` becomes trivial over the completion
at `x`: on a decomposition group its values lie in the group of units `≡ 1` of a complete discrete
valuation ring of residue characteristic zero, which is uniquely divisible. So the class of `A` lies
in `Br(X)` and vanishes at every closed point, and by Lichtenbaum's theorem it is zero. This is not
a way to prove the statement here: Lichtenbaum's theorem is
`exists_matrix_algEquiv_of_forall_isAzumaya`, which is deduced from this statement.

**Outline of a proof.** Let `k̄/k` be an algebraic closure and `G` its Galois group.
1. By Tsen's theorem `K k'` splits `A` for a finite extension `k'/k` of the constants, which one can
   take Galois (`HasseNorm.exists_splitBy_constantCompositum`; it is stated for factor sets, which
   have to be compared with `TwoCocycle`). So the class of `A` is given by a cocycle `c` of
   `Gal(k'/k)` with values in the functions on `X_{k'}`.
2. By the hypothesis for `E = K k'`, at every closed point `c` is cohomologous to a cocycle of units
   (`crossedProductClass_eq_iff`). The orders of these cochains at the finitely many points where
   `c` is not a unit give divisors `D_σ` on `X_{k'}` with `σ D_τ - D_{στ} + D_σ = div c(σ, τ)`.
   Their degrees are a homomorphism to `ℤ`, so they are zero, and the classes `[D_σ]` are a cocycle
   of `G` in `Pic⁰(X_{k̄})`.
3. As this group is divisible and its `H¹` is torsion, one can replace `D_σ` by `D_σ + σ Y - Y` for
   a divisor `Y` of degree zero, over a larger `k'`, such that then `n [D_σ] = 0` for some `n > 0`.
4. For a divisor `F` of degree zero on `X`, the cup product of `[D_σ]` and the Kummer cocycle of `F`
   under the Weil pairing is the value of the class at `F`, up to sign. By the hypothesis the value
   is zero. This formula is the main step that is missing: `IsObstruction.isUnitCoboundary_cup`
   proves it only for the cocycles `[σ D - D]`.
5. So the character of the group of invariant classes of degree zero that `[D_σ]` defines vanishes
   on the classes of the divisors of `X`. These are the kernel of the Brauer obstruction
   (`IsObstruction.exists_invariant`), whose image is a finite subgroup of `Br(k) = ℚ/ℤ`
   (`brInv_bijective`). So the character is an integral multiple `m` of the obstruction. The
   obstruction is the pairing with `[σ D₁ - D₁]` for a divisor `D₁` of degree one such that the
   class of `n D₁` is invariant, by `IsObstruction.isUnitCoboundary_cup`.
6. By Tate's duality `[D_σ] - m [σ D₁ - D₁]` is then a coboundary in `Pic⁰(X_{k̄})`. In this project
   the duality is `mem_of_forall_isUnitCoboundary_cup`, for a finite module with a nondegenerate
   pairing and an isotropic group of cocycles of the right order; `Standard/PeriodObstruction.lean`
   shows how to apply it to the torsion of `Pic⁰(X_{k̄})` and the Kummer cocycles
   (`exists_invariant_degree_of_isUnitCoboundary_pow`). So one can change `c` by a coboundary such
   that its divisor is zero. Then `c` has values in `k'ˣ`, and is the cocycle of a central simple
   `k`-algebra.

This needs further decomposition. The lemmas named are in `Standard/HasseNormFunctionField/`,
`Standard/ObstructionCup.lean`, `Standard/BrauerObstruction.lean`, `Standard/LocalInvariant.lean`,
`Standard/IsotropicCocycles.lean` and `Standard/PeriodObstruction.lean`. -/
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
