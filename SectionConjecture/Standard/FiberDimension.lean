import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.KrullDimension

/-!
# The dimension of the fibers of a morphism

The fiber dimension theorem for a morphism of schemes locally of finite type over a field,
restricted to an irreducible closed subset of the source. It is used in §2 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `02-sequences.tex`, lines 284–298) for the local
fiber bounds of the prefix projections.
-/

open CategoryTheory AlgebraicGeometry

namespace SectionConjecture.Standard

universe u

/-- **Standard result.** The fiber dimension theorem: R. Hartshorne, *Algebraic Geometry*,
GTM 52, Chapter II, Exercise 3.22 (b), (c); see also EGA IV₃, Corollaire 13.1.3
(Chevalley's semicontinuity of the fiber dimension).

Let `X` and `Y` be schemes locally of finite type over a field `K`, let `f : X ⟶ Y` be a
morphism over `K` and let `Z ⊆ X` be closed and irreducible. Put
`n = dim Z - dim (closure (f '' Z))`, a natural number. Every irreducible component of the
fiber of `Z` through a closed point has dimension at least `n` (part (b)). On a nonempty open
subset of `Z`, the local dimension of the fiber is at most `n`: every irreducible closed subset
of the fiber through the point has dimension at most `n` (part (c)). Dimensions are those of
the underlying topological spaces, and `Z` carries its reduced structure.

Searched Mathlib, TauCeti, openai/math and the other pinned dependencies for `fiber`, `fibre`,
`dimension`, `upperSemicontinuous`, `Chevalley`, `generic flatness` and `IsDominant`. TauCeti
has `RelativeDimensionLE` and `topologicalKrullDim_le_add_of_relativeDimensionLE`, the bound of
the dimension of the source by the dimension of the target plus a bound on all fibers; Mathlib
has Chevalley's theorem on constructible images. Neither gives the generic fiber dimension.
This needs further decomposition. -/
theorem exists_fiber_dimension {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) :
    ∃ n : ℕ, topologicalKrullDim Z = n + topologicalKrullDim (closure (f '' Z)) ∧
      (∀ x ∈ Z, IsClosed {x} → ∃ C ⊆ Z ∩ f ⁻¹' {f x}, IsClosed C ∧ IsIrreducible C ∧
        x ∈ C ∧ (n : WithBot ℕ∞) ≤ topologicalKrullDim C) ∧
      ∃ U : Set X, IsOpen U ∧ (U ∩ Z).Nonempty ∧ ∀ x ∈ U ∩ Z, ∀ C ⊆ Z ∩ f ⁻¹' {f x},
        IsClosed C → IsIrreducible C → x ∈ C → topologicalKrullDim C ≤ n := by
  sorry

end SectionConjecture.Standard
