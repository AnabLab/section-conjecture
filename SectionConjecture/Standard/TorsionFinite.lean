import SectionConjecture.AbelianVarieties.Points

/-!
# Finiteness of the torsion of an abelian variety

Multiplication by a positive integer on an abelian variety is an isogeny, so its kernel has
finitely many points over every field. It is used in §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `02-sequences.tex`, lines 290–294): multiplication by a
positive integer does not change the dimension of a closed subset.
-/

open SAV

namespace SectionConjecture.Standard

/-- **Standard result.** D. Mumford, *Abelian Varieties*, §4, Application 2 (`n_A` is an
isogeny of degree `n ^ (2g)`); J. S. Milne, *Abelian Varieties* (2008), Theorem 7.2.
For `n > 0`, multiplication by `n` on an abelian variety `A` over `k` is an isogeny, so it
has finite kernel. Hence the `n`-torsion of `A(K)` is finite for every field extension `K` of
`k`: it embeds in the `n`-torsion of `A` over an algebraic closure of `K`, which has at most
`n ^ (2 dim A)` points.

Searched Mathlib, TauCeti, openai/math and this repository.
`Standard.TateRank.card_torsion_of_ringHom` counts the torsion only in characteristic zero;
openai/math's `SAV.AV.torsion_finite` is about complex tori; TauCeti's
`AbelianVariety.IsIsogeny` only covers multiplication by `-1`. This needs further
decomposition. -/
theorem finite_nsmul_eq_zero {k : Type} [Field k] (A : AbVar k) (K : Type) [Field K]
    [Algebra k K] {n : ℕ} (hn : 0 < n) : Finite {x : A.Point K // n • x = 0} := by
  sorry

end SectionConjecture.Standard
