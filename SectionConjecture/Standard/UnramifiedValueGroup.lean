import SectionConjecture.Foundations.CpExtensions

/-!
# The value group of `k^{ur}`

Adjoining roots of unity of order prime to `p` to a finite extension `k` of `ℚ_p` gives an
unramified extension, so it does not enlarge the value group. Draft §2 (`intnorms.tex` l.426–427)
uses this for `\widehat{k^{ur}}`: its ring of integers has maximal ideal `p O` when `k/ℚ_p` is
unramified.

Searched Mathlib and TauCeti. TauCeti proves that roots of unity of order prime to the residue
characteristic generate unramified extensions
(`NumberTheory/LocalField/Unramified/Existence.lean`,
`isUnramified_unramifiedExtension_of_isPrimitiveRoot`), for its `ValuativeRel` local fields. The
normed subfields of `ℂ_p` used here are not set up as such, and no dependency relates
ramification to the norms of `ℂ_p`.
-/

namespace SectionConjecture.Standard

open SectionConjecture.CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Standard result.** `k^{ur}` has the value group of `k`. Let `k/ℚ_p` be finite and
`k ⊆ ℂ_p`. Every nonzero `x ∈ k[ζ : ζ^m = 1, p ∤ m]` has the norm of some element of `k`.

Such an `x` lies in `k(ζ)` for one root of unity `ζ` of order `m` prime to `p`. The minimal
polynomial of `ζ` over `k` divides `X^m - 1`, which is separable modulo `p`, so `k(ζ)/k` is
unramified (S. Lang, *Algebraic Number Theory*, 2nd ed., Springer GTM 110, 1994, Ch. II, §4,
Proposition 7). Its ramification index is `1`, so its value group is that of `k`. -/
theorem exists_norm_eq_of_mem_adjoin_primeToPRootsOfUnity {x : ℂ_[p]}
    (hx : x ∈ Algebra.adjoin k (primeToPRootsOfUnity p)) (hx0 : x ≠ 0) :
    ∃ y : k, ‖algebraMap k ℂ_[p] y‖ = ‖x‖ := by
  sorry

end SectionConjecture.Standard
