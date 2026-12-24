import SectionConjecture.Foundations.HochschildSerre

/-!
# Finite cohomology passes to extensions

Let `N` be a closed normal subgroup of a profinite group `G`. If `N` and `G ⧸ N` have finite
cohomology in every degree with every finite discrete coefficient module, so has `G`: the
Hochschild–Serre spectral sequence `E₂^{ab} = H^a(G ⧸ N, H^b(N, M)) ⇒ H^{a+b}(G, M)` has finite
`E₂` terms for finite `M`, because `H^b(N, M)` is then a finite discrete `G ⧸ N`-module.

The draft uses this in §5 for the extension `1 → incl(Δ) → Π_v → G_k → 1` of the local group,
`k` a finite extension of `ℚ_p` (splitglobal.tex l.126–129: "All the systems of finite coefficients
in the computations have finite cohomology at each level"), through
`finite_continuousCohomology_local` in `PartI/SplitFactor.lean`.

Searched Mathlib and TauCeti for the Hochschild–Serre spectral sequence and for finiteness of the
cohomology of an extension: TauCeti has the five-term sequence (`Foundations/HochschildSerre.lean`
transports it) and finiteness from an open normal subgroup acting trivially on the coefficients
(`TauCeti.ContinuousCohomology.finite_continuousCohomology_of_isOpen_of_normal`), which needs
`N` open; neither has the spectral sequence or this statement for a closed `N`. openai/math has
spectral sequences only for étale cohomology and intersection theory.
-/

namespace SectionConjecture.Standard

open TauCeti

/-- **Standard result.** Let `N` be a closed normal subgroup of a profinite group `G`. Suppose
that `Hᵇ(N, A)` is finite for every finite discrete `N`-module `A` and every `b`, and that
`Hᵃ(G ⧸ N, B)` is finite for every finite discrete `G ⧸ N`-module `B` and every `a`. Then
`Hⁿ(G, M)` is finite for every finite discrete `G`-module `M` and every `n`.

This is the finiteness of the abutment of the Hochschild–Serre spectral sequence
`H^a(G ⧸ N, H^b(N, M)) ⇒ H^{a+b}(G, M)`, whose `E₂` terms are finite since `H^b(N, M)` is a finite
discrete `G ⧸ N`-module: G. Hochschild and J.-P. Serre, *Cohomology of group extensions*,
Trans. Amer. Math. Soc. 74 (1953), 110–134; J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Thm. 2.4.1 (the spectral sequence for
profinite groups and discrete modules). Searched Mathlib, TauCeti and openai/math, see the module
docstring.

A proof without the spectral sequence: call a discrete `G`-module `X` good if `Hᵇ(N, X)` and
`Hᵃ(G ⧸ N, X ^ N)` are finite for all `a, b ≥ 1`, and show by induction on `n ≥ 1` that
`Hⁿ(G, X)` is finite for good `X`. For `n = 1` this is the inflation–restriction sequence
`0 → H¹(G ⧸ N, X ^ N) → H¹(G, X) → H¹(N, X)`. For the step, embed `X` into `I = Coind_1^G X`,
with quotient `X'`. Then `Hⁿ(G, X') → Hⁿ⁺¹(G, X)` is onto, and `X'` is good: `I` is acyclic for
`N` (a continuous section of `G → G ⧸ N`, L. Ribes and P. Zalesskii, *Profinite Groups*,
Prop. 2.2.2), so `Hᵇ(N, X') ≅ Hᵇ⁺¹(N, X)`; and `I ^ N ≅ Coind_1^{G ⧸ N} X` is acyclic for `G ⧸ N`,
while `X' ^ N` is an extension of a submodule of `H¹(N, X)`, finite, by `I ^ N ⧸ X ^ N`, whose
`Hᵃ` embeds into `Hᵃ⁺¹(G ⧸ N, X ^ N)`. A finite discrete module is good by hypothesis, and
`H⁰(G, M) ⊆ M` is finite. -/
theorem finite_continuousCohomology_of_normal {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    (hNfin : ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction N A] [ContinuousSMul N A] [Finite A] (b : ℕ),
      Finite (continuousCohomology b (ofDiscreteModule ℤ N A)))
    (hQfin : ∀ (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction (G ⧸ N) B] [ContinuousSMul (G ⧸ N) B] [Finite B] (a : ℕ),
      Finite (continuousCohomology a (ofDiscreteModule ℤ (G ⧸ N) B)))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (n : ℕ) :
    Finite (continuousCohomology n (ofDiscreteModule ℤ G M)) := by
  sorry

end SectionConjecture.Standard
