import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Curves.Places
import TauCeti.Algebra.CentralSimple.Index

/-!
# The theorem of Roquette and Lichtenbaum on the relative Brauer group of a p-adic curve

Let `K` be the function field of a smooth proper geometrically integral curve `X` over a finite
extension `k` of `ℚ_p`. The kernel of `Br(k) → Br(K)` consists of the classes whose order divides
the index of `X`, the greatest common divisor of the degrees of the closed points of `X`. That
these classes lie in the kernel is `isSplittingField_of_forall_index_dvd_degree`.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** The theorem of Roquette and Lichtenbaum on the relative Brauer group of a
curve over a `p`-adic field. Let `X` be a smooth proper geometrically integral curve over a finite
extension `k` of `ℚ_p`, with function field `K`. If the index of a central simple `k`-algebra `C`
divides the index of `X`, that is, the degree of every closed point of `X`, then `K` splits `C`.

P. Roquette, *Splitting of algebras by function fields of one variable*, Nagoya Math. J. 27 (1966),
625–642, Theorem 1; S. Lichtenbaum, *Duality theorems for curves over p-adic fields*, Invent. Math.
7 (1969), 120–136, Theorem 3: the kernel of `Br(k) → Br(K)` is the subgroup of `Br(k) = ℚ/ℤ` of
order the index `i` of `X`, which is the group of all classes killed by `i`. Over `k` the order of a
class equals the index of the algebra (J.-P. Serre, *Local Fields*, Chapter XIII, §3, Corollary 3 of
Proposition 7), so a class is killed by `i` if and only if the index of the algebra divides `i`.
The hypothesis says that the index of `C` divides `i`: the degrees of the divisors of `X` are the
multiples of `i` (`IsCurveIndex` in `Standard/LichtenbaumIndex.lean`).

Only the deep inclusion is stated. The other one, that the index of `C` divides the degree of every
closed point if `K` splits `C`, is elementary and holds over every field: compare `index_dvd_degree`
(`Standard/IndexDvdFinrank.lean`) and, for algebras of prime index, `dvd_deg_of_not_isDomain_tensor`
(`Standard/BrauerSpecialization.lean`).

**Outline of a proof.** Let `P` be the period of `X` and `b` the Brauer obstruction, a homomorphism
from the group of Galois invariant divisor classes on `X_{K̄}` to `Br(k)`. Its image is the kernel
of `Br(k) → Br(K)`: if `σ D - D = div g_σ` and `g_σ · σ g_τ = c(σ, τ) g_{στ}`, then `g` trivializes
the constant cocycle `c` over `K`, and conversely. The image of `b` is a finite cyclic group, and
its order is divisible by the index, as `b(D) = 0` implies that the class of `D` has a divisor over
`k` and thus a degree divisible by `i`: this uses that the period divides every integer which kills
the obstructions of degree zero, by Tate's local duality. For these steps this project has
`exists_isObstruction` (`Standard/BrauerObstruction.lean`), `IsObstruction.dvd_degree`
(`Standard/InvariantDivisorDegree.lean`), `exists_invariant_degree_of_isUnitCoboundary_pow`
(`Standard/PeriodObstruction.lean`) and `dvd_of_degree_obstruction`
(`Standard/PeriodIndexRelation.lean`), which is stated for an abstract homomorphism `b`; the
obstruction itself is only given by unit cocycles (`IsObstruction`), not yet as a homomorphism to
`Br(k)`. For central simple algebras over `k` the project has the local invariant
(`brInv_bijective` in `Standard/LocalInvariant.lean`) and the splitting of a division algebra by
the extensions of degree divisible by its index (`isSplittingField_of_dvd_finrank` and
`isSplittingField_iff_finrank_nsmul_eq_zero` in `Standard/LocalDivisionAlgebraSplitting.lean`).
What is missing is the comparison of the unit cocycles of the obstruction with central simple
algebras over `k` and `K`.

Searched Mathlib, openai/math, TauCeti, Stacks, ClassFieldTheory and this project for Roquette,
Lichtenbaum, relative Brauer groups and splitting by function fields: no statement of this theorem
was found, only the lemmas named above. This needs further decomposition. -/
theorem isSplittingField_of_forall_index_dvd_degree (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (K : Type) [Field K] [Algebra k K]
    (hK : IsCurveFunctionField k K) (C : Type) [Ring C] [Algebra k C] [FiniteDimensional k C]
    [Algebra.IsCentral k C] [IsSimpleRing C]
    (h : ∀ P : Place k K, TauCeti.Algebra.index k C ∣ P.degree) :
    TauCeti.Algebra.IsSplittingField k C K := by
  sorry

end SectionConjecture.Standard
