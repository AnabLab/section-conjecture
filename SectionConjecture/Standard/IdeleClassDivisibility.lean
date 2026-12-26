import SectionConjecture.Standard.SIdeles

/-!
# Divisibility of the `S`-idèle classes of `K_S`

The global input to the local divisibility argument in Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, Corollary 10.11.6.
-/

namespace SectionConjecture.Standard

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- **Standard result.** For a finite set `S` containing the prime `p`, multiplication by `p`
on the `S`-idèle classes of `K_S` is surjective.

J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
2008, Theorem 10.11.5, p. 708, proof on pp. 709–710. The places of `K` here are all places
above the rational primes of `S` and all archimedean places. In particular they contain
`S_p ∪ S_∞`. The group is written additively, as the cokernel of `E_S → J_S` in the exact
sequence on p. 710. This also applies at `p = 2`.

Searched this project, Mathlib, TauCeti and openai/math for divisibility of idèle classes
over a maximal extension unramified outside a finite set. The class formation results
do not give this divisibility. The proof in the book uses Washington's theorem (10.11.4)
and the pro-`p` results of §10.9. It must be independent of the local divisibility deduced
from it in Corollary 10.11.6. Needs further decomposition. -/
theorem exists_nsmul_eq_of_ideleClassesS (S : Finset ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ S)
    (x : (ideleClassesS K Kb S).obj.V) :
    ∃ y : (ideleClassesS K Kb S).obj.V, p • y = x := by
  sorry

end SectionConjecture.Standard
