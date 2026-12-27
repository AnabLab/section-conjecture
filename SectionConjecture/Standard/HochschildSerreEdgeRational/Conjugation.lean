import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic

/-!
# Conjugation on continuous cohomology

For an embedding with normal image, use the inverse conjugation map on the group
and the given action on coefficients. These definitions are shared by the edge map
and the representation of the quotient on first cohomology.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

section Conj

variable {R : Type} [CommRing R] [TopologicalSpace R] {G N : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group N] [TopologicalSpace N] [IsTopologicalGroup N]

/-- **Conjugation on the coefficients.** For `j : N → G`, `g ∈ G` and `α : N → N` with
`j (α n) = g⁻¹ * j n * g`, the action `m ↦ g • m` of `g` on `M` is a morphism from the restriction
of `M` to `N` along `j ∘ α` to its restriction along `j`. -/
noncomputable def conjResHom (j : N →ₜ* G) (M : TopRep R G) (g : G) (α : N →ₜ* N)
    (hα : ∀ n, j (α n) = g⁻¹ * j n * g) :
    TopRep.res (α : N →* N) (TopRep.res (j : N →* G) M) ⟶ TopRep.res (j : N →* G) M :=
  TopRep.ofHom
    { toContinuousLinearMap := M.ρ g
      isIntertwining' := fun n ↦ by
        change M.ρ g ∘L M.ρ (j (α n)) = M.ρ (j n) ∘L M.ρ g
        rw [hα, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul,
          ← map_mul]
        congr 1
        group }

/-- **The conjugation action** `g_*` of `g ∈ G` on `Hⁿ(N, M)` (J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, Ch. I, §5): the map induced by
`α : N → N`, with `j (α n) = g⁻¹ * j n * g`, and the action of `g` on `M` (`conjResHom`). On
inhomogeneous cochains it is `c ↦ ((n₁, …, nₖ) ↦ g • c (α n₁, …, α nₖ))`. When `j` is injective,
`α` is determined by `g`. -/
noncomputable def conjAction (j : N →ₜ* G) (M : TopRep R G) (g : G) (α : N →ₜ* N)
    (hα : ∀ n, j (α n) = g⁻¹ * j n * g) (n : ℕ) :
    continuousCohomology n (TopRep.res (j : N →* G) M) ⟶
      continuousCohomology n (TopRep.res (j : N →* G) M) :=
  ContinuousCohomology.map α (conjResHom j M g α hα) n

end Conj

end SectionConjecture.Standard
