import Mathlib.NumberTheory.Padics.PadicIntegers
import SectionConjecture.PartI.CohomologySpecialization

/-!
# Continuous cohomology with coefficients in a rationalized lattice

For a compact group `G` and a `ℤ_p`-lattice `X` in a `ℚ_p`-representation `Y`, every class of
`Hⁿ(G, Y)` becomes, after multiplication by a power of `p`, the specialization of a class of
`Hⁿ(G, X)`. Draft §5 uses it to pass from `ℚ_p`-coefficients to the integral edge classes of
`MetroClassesLim.lean` (splitglobal.tex l.352–375, through `exists_sub_eq_inflH2`).
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Standard result.** Let `G` be a compact group, `Y` a continuous `ℚ_p`-representation of `G`
and `X ⊆ Y` a `G`-stable open `ℤ_p`-lattice, given by an equivariant open embedding
`f : X → Y` whose image spans `Y` over `ℚ_p` (every `y` has `p^a y ∈ f(X)`). Then for every
class `c ∈ Hⁿ(G, Y)` some `p^a c` is the specialization of a class of `Hⁿ(G, X)`.

A continuous cochain `Gⁿ⁺¹ → Y` has compact image, which is covered by the increasing open sets
`p^{-a} f(X)`, so it has values in one of them; then `p^a` times the cochain is `f` composed
with a continuous cochain with values in `X`, which is a cocycle and equivariant when the
original one is, as `f` is injective. So `Hⁿ(G, Y) = Hⁿ(G, X) ⊗ ℚ_p` (J. Tate, *Relations
between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2). Searched Mathlib,
TauCeti and this repository: only the specialization map `cohomologySpecialization` and its
compatibilities with maps and cup products exist. -/
theorem exists_pow_smul_eq_cohomologySpecialization [CompactSpace G] {X : TopRep ℤ_[p] G}
    {Y : TopRep ℚ_[p] G} (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (hfe : Topology.IsOpenEmbedding f)
    (hspan : ∀ y : Y, ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range f) (n : ℕ)
    (c : continuousCohomology n Y) :
    ∃ (a : ℕ) (b : continuousCohomology n X),
      (p : ℚ_[p]) ^ a • c = cohomologySpecialization f hf n b := by
  sorry

end SectionConjecture.Standard
