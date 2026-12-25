import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.MetricSpace.Ultra.Basic
import SectionConjecture.Standard.BanachLatticeTower
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic

/-!
# Cohomology of a `ℚ_p`-Banach representation above the cohomological dimension

For a profinite group `Q` with `cd_p Q ≤ n` and a `ℚ_p`-Banach space `W` on which `Q` acts
continuously, the continuous cohomology `Hⁱ(Q, W)` vanishes for every `i > n`
(`subsingleton_continuousCohomology_of_banach`). The vanishing of `H³` in the rational
Hochschild–Serre argument of `Standard/HochschildSerreCupRational.lean` is the case `n = 2`.
-/

namespace SectionConjecture.Standard

open TauCeti

/-- **Standard result.** Let `Q` be a profinite group with `cd_p Q ≤ n`, and let `W` be a
`ℚ_p`-Banach space, with ultrametric norm, on which `Q` acts continuously: the action map
`Q × W → W` is continuous (`hρ`). Then `Hⁱ(Q, W) = 0` for continuous cochains, for every `i > n`.

As `Q` is compact and acts continuously, the vectors whose orbit stays in the unit ball form an
open, bounded, `Q`-stable `ℤ_p`-lattice `W°` (a `ℤ_p`-module as the norm is ultrametric). The
quotients `W°/p^m W°` are discrete `p`-primary torsion modules with continuous action, so
`Hⁱ(Q, W°/p^m) = 0` for `i > n`, and the maps `Hⁿ(Q, W°/p^{m+1}) → Hⁿ(Q, W°/p^m)` are onto as
`Hⁿ⁺¹(Q, W°/p) = 0`. So the `lim¹` term vanishes and `Hⁱ(Q, W°) = lim_m Hⁱ(Q, W°/p^m) = 0` for
`i > n` (J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976),
257–274, §2, Proposition 2.2). Finally `Hⁱ(Q, W) = Hⁱ(Q, W°) ⊗ ℚ_p`, since a continuous cochain on
the compact group `Q` has bounded image. See also J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Ch. II, §7 (continuous cohomology with
coefficients `lim T/p^m` and `T ⊗ ℚ_p`).

The norm is ultrametric, as usual for `p`-adic Banach spaces: the argument needs a bounded open
`ℤ_p`-lattice, which for instance `ℓ¹(ℕ, ℚ_p)` with its `ℓ¹`-norm does not have.

Searched Mathlib, TauCeti, openai/math and this repository for continuous cohomology with
`ℚ_p`-Banach, or any non-discrete, coefficients: `TauCeti.CohomologicalDimensionLE` and the
vanishing results around it concern discrete torsion modules, and the comparison with inverse
limits in `Standard/ContinuousCohomologyLimit.lean` is for towers of finite modules.

This needs further decomposition. -/
theorem subsingleton_continuousCohomology_of_banach {Q : Type} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hcd : CohomologicalDimensionLE.{0} p Q n)
    {W : Type} [NormedAddCommGroup W] [IsUltrametricDist W] [NormedSpace ℚ_[p] W]
    [CompleteSpace W] (ρ : ContRepresentation ℚ_[p] Q W)
    (hρ : Continuous fun x : Q × W ↦ ρ x.1 x.2) {i : ℕ} (hi : n < i) :
    Subsingleton (continuousCohomology i (TopRep.of ρ)) :=
  BanachVanishing.subsingleton_continuousCohomology p hcd ρ hρ hi

end SectionConjecture.Standard
