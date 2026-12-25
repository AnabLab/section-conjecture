import SectionConjecture.Foundations.ContinuousCoinduction

/-!
# Inflation–restriction in degree one for topological coefficients

For a continuous surjection `f : G → Q` from a compact group onto a Hausdorff group, with kernel
`N`, and a topological representation `X` of `G` on which `G` acts continuously, a class of
`H¹(G, X)` that restricts to zero on `N` is inflated from `H¹(Q, X^N)`
(`exists_inflation_eq_of_restriction_eq_zero`). Here `X^N` is the representation
`Foundations.ContinuousCoinduction.invQ f hf X` of `Q` on the invariants of `N`.
-/

namespace SectionConjecture.Standard

open CategoryTheory SectionConjecture.Foundations.ContinuousCoinduction

/-- **Standard result.** Inflation–restriction in degree one. Let `f : G → Q` be a continuous
surjection from a compact group onto a Hausdorff group, whose kernel `N` is the image of
`j : N → G` (`hjf`), and let `X` be a topological representation of `G` on which `G` acts
continuously: the action map `G × X → X` is continuous (`hX`). Then every class of `H¹(G, X)`
whose restriction to `N` vanishes is inflated from `H¹(Q, X^N)`, that is, the sequence
`H¹(Q, X^N) → H¹(G, X) → H¹(N, X)` is exact. Here `X^N = invQ f hf X` is the representation of
`Q = G ⧸ N` on the invariants of `N`, and inflation is the map induced by `f` and the inclusion
`invQι f hf X : X^N → X`.

A continuous cocycle `c` whose restriction to `N` is the coboundary of `x ∈ X` becomes zero on `N`
after subtracting the coboundary of `x` (a continuous cochain, by `hX`). It is then constant on
the cosets of `N`, takes values in `X^N`, and descends to a continuous cocycle of `Q`, as `f` is a
quotient map (`G` is compact and `Q` Hausdorff). J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, (1.6.7), for discrete modules; the argument
is the same for continuous cochains with values in a topological module.

Searched Mathlib, TauCeti and openai/math. TauCeti proves this exactness on its explicit
low-degree complex (`TauCeti.ContCohomology.explicitInfRes_exact`), for any topological module
with a continuous action. But it compares that complex with Mathlib's `continuousCohomology`
(`TauCeti.ContCohomology.explicitH1IsoContinuousCohomology`) only for discrete modules. Nothing
covers `continuousCohomology` with topological coefficients.

This needs further decomposition. -/
theorem exists_inflation_eq_of_restriction_eq_zero {G Q N : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
    (hjf : (j : N →* G).range = (f : G →* Q).ker)
    {k : Type} [CommRing k] [TopologicalSpace k] (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) X)) 1).hom x = 0) :
    ∃ y : continuousCohomology 1 (invQ f hf X),
      (ContinuousCohomology.map f (invQι f hf X) 1).hom y = x := by
  sorry

end SectionConjecture.Standard
