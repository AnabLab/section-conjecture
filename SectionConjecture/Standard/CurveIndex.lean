import SectionConjecture.Curves.Pi1
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The index of a p-adic curve whose fundamental group splits

The index of a curve is the greatest common divisor of the degrees of its divisors, that is, the
positive generator of the subgroup of `ℤ` formed by these degrees.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** J. Stix, *On the period-index problem in light of the section
conjecture*, Amer. J. Math. 132 (2010), 157–180 (arXiv:0802.4125), Theorem 15 (§5.3): let `X` be
a smooth projective curve of genus `g > 0` over a finite extension `k` of `ℚ_p` such that
`π₁(X/k)` splits. Then the index of `X` is a power of `p`. In other words, for some `n` there is a
divisor of degree `p ^ n`, and `p ^ n` divides the degree of every divisor.

The genus must be positive: for a conic without rational points `π₁(X) = G_k` splits, and the
index is `2`.

The proof of the source: by Mattuck's theorem and the vanishing of the Brauer obstruction on
torsion classes (Proposition 12, from the section), the relative Brauer group of `Pic⁰` is a
`p`-group, so the period is a power of `p` (Corollary 14, with S. Lichtenbaum, *Duality theorems
for curves over p-adic fields*, Invent. Math. 7 (1969), Theorem 3). Lichtenbaum's relations
between period, index and genus (loc. cit., Theorem 7), applied to a cover of even degree to which
the section lifts, then give the index.

Searched Mathlib, openai/math, TauCeti and the other pinned dependencies for the period and the
index of curves and for Lichtenbaum's duality: none is formalized. This needs further
decomposition. -/
theorem exists_index_eq_prime_pow_of_section (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 0 < genus k F) (s : GaloisSection k F) :
    ∃ n : ℕ, (∃ A : Divisor k F, A.deg = (p : ℤ) ^ n) ∧
      ∀ A : Divisor k F, (p : ℤ) ^ n ∣ A.deg := by
  sorry

end SectionConjecture.Standard
