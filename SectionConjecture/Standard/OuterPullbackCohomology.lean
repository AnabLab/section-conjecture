import SectionConjecture.PartI.Approximation
import SectionConjecture.PartI.MetroClasses
import SectionConjecture.Standard.TwistCohomologyFinite

/-!
# Integral cohomology with coefficients in a twist

Standard input of draft §5 (splitglobal.tex l.330–334) for step P4 (#1103):
`finite_continuousCohomology_twistRep`, continuous cohomology with coefficients in a twist
`ℤ_p(ψ)` is a finitely generated `ℤ_p`-module for a group with finite `p`-primary cohomology.
This gives the integral trace of l.334, "The trace exists also over `ℤ_p`". The groups `Π` and
`Π_v` have finite `p`-primary cohomology by `PartI/OuterPullbackFinite.lean`.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

/-- **Standard result.** For a profinite group `G` whose cohomology with finite `p`-primary
coefficients is finite on every open subgroup and a continuous character `ψ : G → ℤ_p^×`, the
continuous cohomology `Hⁱ(G, ℤ_p(ψ))` (continuous cochains for the `p`-adic topology) is a
finitely generated `ℤ_p`-module. Indeed `Hⁱ(G, ℤ_p(ψ)) = lim_n Hⁱ(G, ℤ/p^n(ψ))` since these
groups are finite, and `Hⁱ(G, ℤ_p(ψ))/p` injects into the finite group `Hⁱ(G, 𝔽_p(ψ))`.
J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), Proposition 2.2;
J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Corollary 2.7.6.

Searched Mathlib, TauCeti and openai/math (`.lake/packages/OAI/lean/OAI/`) for finite generation
of continuous cohomology over `ℤ_p` and for continuous cohomology of `ℤ_p`-coefficients as an
inverse limit: neither is there. This repository has the injectivity half for finite levels,
`Standard.eq_zero_of_map_eq_zero_of_isInverseLimit`, and `Standard.finite_tateRep_H1` in degree
one for Tate modules. -/
theorem finite_continuousCohomology_twistRep (p : ℕ) [Fact p.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (hG : PartI.HasFinitePCohomology p G) (ψ : G →* ℤ_[p]ˣ)
    (hψ : Continuous ψ) (i : ℕ) :
    Module.Finite ℤ_[p] (continuousCohomology i (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G))) :=
  PadicCochains.finite_continuousCohomology_twistRep_of_hasFinitePCohomology hG ψ hψ i

end SectionConjecture.Standard
