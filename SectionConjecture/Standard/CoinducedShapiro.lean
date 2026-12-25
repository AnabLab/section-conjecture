import SectionConjecture.Standard.PermutationModule

/-!
# Shapiro's lemma for coinduced representations of an open subgroup

Let `U` be an open subgroup of a profinite group `G` and `W` a topological representation of
`U`. The coinduced representation `Coind_U^G W` is the module of continuous maps `f : G → W`
with `f (u g) = u • f g`, with `G` acting by right translation. A representation `Y` of `G`
with a `U`-map `π : Y → W` is coinduced from `W` when `y ↦ (g ↦ π (g • y))` is an isomorphism
`Y ≅ Coind_U^G W`. Since `U` is open, evaluation at representatives `t j` of the right cosets
`U t j` identifies `Coind_U^G W` with `∏_j W`. So `Y` is coinduced exactly when
`y ↦ (π (t j • y))_j` is an isomorphism of topological modules.

Shapiro's lemma says that restriction to `U` followed by `π` is then an isomorphism
`Hⁿ(G, Y) ≅ Hⁿ(U, W)`. We state it for a finite direct sum of such representations, which is
the form used for the orbit decomposition in draft §5, Lemma 5.2 (`lem:approx`,
splitglobal.tex l.209–216).
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory

/-- **Standard result.** Shapiro's lemma for a finite sum of coinduced representations of an
open subgroup. Let `U` be an open subgroup of a profinite group `G`, with representatives `t j`
of its right cosets. Let `π k : Y → W k` be maps of `U`-representations such that
`y ↦ (π k (t j • y))_{k,j}` is an isomorphism of topological modules, so that `Y` is the
direct sum of the coinduced representations `Coind_U^G (W k)`. Then restriction to `U`
followed by the maps `π k` is an isomorphism `Hⁿ(G, Y) ≅ ∏_k Hⁿ(U, W k)` of continuous
cohomology.

This is Shapiro's lemma, J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*,
2nd ed., Springer, 2008, Proposition 1.6.4, together with the additivity of cohomology in finite
direct sums. For continuous cochains with topological coefficients see J. Tate, *Relations
between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2: the Frobenius reciprocity
isomorphism of cochains holds for any topological module, and since `G/U` is finite and
discrete, restriction to `U` followed by `π` is a quasi-isomorphism of continuous cochains.

Searched Mathlib, TauCeti and openai/math. TauCeti proves Shapiro's lemma for discrete
coefficients (`ContCohomology/Shapiro/AllDegrees.lean`). This project proves it for permutation
modules (`Standard.bijective_shapiroMap`) and for functions on a finite `G`-set with values in a
representation of `G` (`Standard.OrbitShapiro.sh_surjective_and_proj`), where the fibre is a
representation of all of `G`. -/
theorem bijective_map_pi_of_coinduced {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) {κ ι : Type} [Finite κ] [Finite ι]
    (t : ι → G) (ht : ∀ g : G, ∃! j, g * (t j)⁻¹ ∈ U)
    (Y : TopRep.{0} R G) (W : κ → TopRep.{0} R U)
    (π : ∀ k, TopRep.res (permRep.subtypeHom U : U →* G) Y ⟶ W k)
    (e : Y.V ≃L[R] ((k : κ) → ι → (W k).V))
    (he : ∀ y k j, e y k j = (π k).hom (Y.ρ (t j) y)) (n : ℕ) :
    Function.Bijective fun x : continuousCohomology n Y ↦
      fun k ↦ ContinuousCohomology.map (permRep.subtypeHom U) (π k) n x := by
  sorry

end SectionConjecture.Standard
