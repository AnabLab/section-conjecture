import SectionConjecture.PartI.Approximation
import SectionConjecture.PartI.GlobalImage

/-!
# Finiteness of the cohomology of the arithmetic fundamental groups

Standard inputs of draft §5 (splitglobal.tex l.289–295 and l.330–334) for step P4 (#1103).

* `hasFinitePCohomology_outerPullback_galS`, `hasFinitePCohomology_outerPullback_local`: the
  groups `Π` over `G_{K,S}` and `Π_v` over `G_k` have finite cohomology with finite `p`-primary
  coefficients, bounded in degree, on every open subgroup (the hypothesis of `lem:approx`).
* `finite_continuousCohomology_twistRep`: continuous cohomology with coefficients in a twist
  `ℤ_p(ψ)` is a finitely generated `ℤ_p`-module for such a group. This gives the integral trace
  of l.334, "The trace exists also over `ℤ_p`".
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

/-- **Standard result.** Let `F/K` be the function field of a curve of genus `g ≥ 2` over a
number field, `p` an odd prime in the finite set `S`, and `ρ : G_{K,S} → Out(Δ)` a continuous
outer action on `Δ = GeomProP K F p`. Then `Π = Δ ⋊ G_{K,S}` (the pullback `OuterPullback ρ`)
has finite cohomology in every degree, vanishing above a uniform bound, on every open subgroup
and for every finite discrete `p`-primary coefficient module (draft §5, splitglobal.tex
l.289–295). An open subgroup of `Π` is an extension of an open subgroup of `G_{K,S}` by an open
subgroup of `Δ`, a pro-`p` surface group (one-relator, Poincaré duality of dimension two). The
Hochschild–Serre spectral sequence combines the finiteness and `cd_p ≤ 2` of `G_{K',S}` for `p`
odd with the finiteness and `cd_p = 2` of the surface group. J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, Theorem 8.3.20,
Proposition 8.3.18, Theorem 2.1.5 (Hochschild–Serre) and Chapter III, §9 (Demuškin groups). -/
theorem hasFinitePCohomology_outerPullback_galS {K F : Type} [Field K] [NumberField K] [Field F]
    [Algebra K F] [CharZero F] (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hp : Odd p) (hpS : p ∈ S)
    {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
    (hρ : Continuous ρ) :
    PartI.HasFinitePCohomology p (OuterPullback ρ) := by
  sorry

/-- **Standard result.** Let `F/K` be the function field of a curve of genus `g ≥ 2` over a
number field, `k` a finite extension of `ℚ_p` and `ρ : G_k → Out(Δ)` a continuous outer action
on `Δ = GeomProP K F p`. Then `Π_v = Δ ⋊ G_k` (the pullback `OuterPullback ρ`) has finite
cohomology in every degree, vanishing above a uniform bound, on every open subgroup and for every
finite discrete `p`-primary coefficient module (draft §5, splitglobal.tex l.289–295). Each open
subgroup is an extension of the absolute Galois group of a finite extension of `k` (finite
cohomology and `cd_p = 2` by Tate) by a pro-`p` surface group, and the Hochschild–Serre spectral
sequence applies. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Theorem 7.1.8, Corollary 7.2.5 and Theorem 2.1.5. -/
theorem hasFinitePCohomology_outerPullback_local {K F : Type} [Field K] [NumberField K] [Field F]
    [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {ρ : Field.absoluteGaloisGroup k →* ContinuousOut (GeomProP K F p)} (hρ : Continuous ρ) :
    PartI.HasFinitePCohomology p (OuterPullback ρ) := by
  sorry

/-- **Standard result.** For a profinite group `G` whose cohomology with finite `p`-primary
coefficients is finite on every open subgroup and a continuous character `ψ : G → ℤ_p^×`, the
continuous cohomology `Hⁱ(G, ℤ_p(ψ))` (continuous cochains for the `p`-adic topology) is a
finitely generated `ℤ_p`-module. Indeed `Hⁱ(G, ℤ_p(ψ)) = lim_n Hⁱ(G, ℤ/p^n(ψ))` since these
groups are finite, and `Hⁱ(G, ℤ_p(ψ))/p` injects into the finite group `Hⁱ(G, 𝔽_p(ψ))`.
J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), Proposition 2.2;
J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Corollary 2.7.6. -/
theorem finite_continuousCohomology_twistRep (p : ℕ) [Fact p.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (hG : PartI.HasFinitePCohomology p G) (ψ : G →* ℤ_[p]ˣ)
    (hψ : Continuous ψ) (i : ℕ) :
    Module.Finite ℤ_[p] (continuousCohomology i (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G))) := by
  sorry

end SectionConjecture.Standard
