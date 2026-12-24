import SectionConjecture.Foundations.RetainedIdempotent

/-!
# The idempotents of the characters of exact order `p^n`

For K1 (#711, splitglobal.tex l.456–466). Let `G` be a finite abelian group of exponent dividing
`p^n`. The characters of `G` of exact order `p^n` are those nontrivial on `P = G^{p^{n-1}}`, so
the sum of their idempotents is `1 − ε_P`. Grouped by kernel, with `RetainedIdempotent.lean`'s
`newKernelNum` (`N` times the sum over the characters with a given kernel), this reads
`retainedNum p n ∅ = N·1 − N ε_P`.
-/

noncomputable section

namespace SectionConjecture.GroupRing

variable {G : Type*} [CommGroup G] [Fintype G]

/-- **Standard result.** The sum of the idempotents of the characters of exact order `p^n` of a
finite abelian group `G` of exponent dividing `p^n` is `1 − ε_P` for `P = G^{p^{n-1}}`. Times
`N = |G|`, with the characters grouped by kernel (`newKernelNum`, the kernels `W` with `G/W` cyclic
of order `p^n`):
`Σ_W (N ε_W − N ε_{W⁺}) = N ε_⊥ − N ε_P`, that is, `retainedNum p n ∅ = averagingNum ⊥ −
averagingNum P`.

J.-P. Serre, *Linear representations of finite groups*, Graduate Texts in Mathematics 42,
Springer, 1977, §2.6, Theorem 8 and its corollary: the `e_χ = |G|⁻¹ Σ_s χ(s⁻¹) s` are orthogonal
idempotents with sum `1`, and, by the orthogonality relations (§2.3, Theorem 3), the sum of the
`e_χ` over the characters trivial on a subgroup `A` is `ε_A`. For abelian `G` the characters are
the homomorphisms `G → ℂ^×`. A character `χ` of exact order `p^n` has kernel `W` with `G/W` cyclic
of order `p^n`, and the characters with kernel exactly `W` sum to `ε_W − ε_{W⁺}` (the characters
trivial on `W` minus those trivial on `W⁺`). Those of order dividing `p^{n-1}` are the ones
trivial on `P`. -/
theorem retainedNum_empty {p n : ℕ} (hp : p.Prime) (hG : ∀ g : G, g ^ p ^ n = 1) :
    retainedNum p n (∅ : Set (Subgroup G)) =
      averagingNum ⊥ - averagingNum (powMonoidHom (p ^ (n - 1)) : G →* G).range := by
  sorry

end SectionConjecture.GroupRing

end
