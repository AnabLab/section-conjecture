import SectionConjecture.PartI.FrobeniusBound

/-!
# A Frobenius bound forces `p`-rank zero

In Lemma 2.2 (`intnorms.tex`, lines 103–126) and Lemma 4.1 (`splitlocal.tex`, lines 179–201),
the geometric special fibre satisfies the kernel criterion `ker F^D ⊆ ker [p^(D-1)]` of
`PartI/FrobeniusBound.lean`. The reduction to formal points uses that such a fibre has no point
of order `p` (`splitlocal.tex`, lines 197–199: "the dual Frobenius bound implies `p`-rank
zero"). This is the converse of `exists_frobeniusBound_of_no_geometric_p_torsion`.

Searched Mathlib, TauCeti and openai/math. Mathlib and TauCeti have no `p`-rank, Cartier duality
or relative Frobenius of abelian varieties. openai/math has Cartier duality of finite
commutative Hopf algebras (`OAI/AlgebraicGeometry/AbelianScheme/CartierDuality/`) and, for
ordinary abelian schemes (`p`-rank equal to the dimension), the identification of the
Frobenius kernel with `μ_p^g`
(`OAI/AlgebraicGeometry/Picard/Homomorphisms/UnbundledOrdinaryFiber.lean`). It has nothing
for `0 < f < g`, so the statement below doesn't follow from it.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory
open scoped MonObj

/-- **Standard result.** Let `X` be the fibre of the abelian scheme `G` at `j`, an abelian
variety over an algebraically closed field `k` of characteristic `p`, and let `D ≥ 1`. Suppose
that on the points over every `k`-algebra of characteristic `p`, the kernel of the `D`-th
iterate of relative Frobenius lies in `X[p^(D-1)]`. Then `X(k)` has no point of order `p`, that
is, `X` has `p`-rank zero.

Proof in the literature. Suppose that `X` has `p`-rank `f > 0`. The `p`-rank is invariant under
isogeny and `Xᵛ` is isogenous to `X`, so `Xᵛ[p^D](k) ≅ (ℤ/p^D)^f`. Over the perfect field `k`,
`Xᵛ[p^D]` is the product of its connected part and its étale part, which is `(ℤ/p^D)^f`. The
Cartier dual of `Xᵛ[p^D]` is `X[p^D]`, so `μ_{p^D}^f` is a closed subgroup scheme of `X`
(D. Mumford, *Abelian Varieties*, 2nd ed., 1974, §15: the kernel of the dual isogeny is the
Cartier dual of the kernel, and the `p`-rank). Relative Frobenius acts on `μ_{p^D}` by
`ζ ↦ ζ^p`. So `F^D` kills the point `1 + t` of `μ_{p^D}` over `k[t]/(t^{p^D})`, while its
`p^(D-1)`-multiple is `1 + t^{p^(D-1)} ≠ 1`. This contradicts the hypothesis.

Searched Mathlib, TauCeti and openai/math for a Lean proof: none has it (see the module
docstring). -/
theorem eq_zero_of_nsmul_eq_zero_of_frobeniusBound {S : Type} [CommRing S]
    (G : Over (Spec (.of S))) [GrpObj G] [IsCommMonObj G] [IsProper G.hom]
    [GeometricallyConnected G.hom] [Smooth G.hom] (p : ℕ) [Fact p.Prime]
    {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (j : S →+* k) {D : ℕ} (hD : 1 ≤ D)
    (h : ∀ (R : Type) [CommRing R] [CharP R p] (f : k →+* R) (x : GroupPoint G (f.comp j)),
      pointFrobenius G p D (f.comp j) x = 0 → p ^ (D - 1) • x = 0)
    (x : GroupPoint G j) (hx : p • x = 0) : x = 0 := by
  sorry

end SectionConjecture.Standard
