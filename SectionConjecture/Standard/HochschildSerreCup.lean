import SectionConjecture.Foundations.HochschildSerre
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic

/-!
# Filtration three vanishes over a quotient of cohomological dimension two

Let `N` be a closed normal subgroup of a profinite group `G`. The Hochschild–Serre spectral
sequence `E₂^{ab} = H^a(G ⧸ N, H^b(N, M)) ⇒ H^{a+b}(G, M)` filters `Hⁿ(G, M)` by
`Hⁿ = F⁰ ⊇ F¹ ⊇ ⋯ ⊇ Fⁿ ⊇ Fⁿ⁺¹ = 0`, where `F¹Hⁿ` is the kernel of restriction to `N` and `FⁿHⁿ`
is the image of inflation from `Hⁿ(G ⧸ N, M ^ N)`. The filtration is multiplicative,
`Fⁱ ⌣ Fʲ ⊆ Fⁱ⁺ʲ`. So for a pairing `A × B → C` of discrete `G`-modules, a class
`a ∈ H²(G, A)` restricting to zero on `N` and a class `b ∈ H²(G, B)` inflated from `G ⧸ N`, the
cup product `a ⌣ b` lies in `F³H⁴(G, C)`. Its graded pieces are subquotients of
`H³(G ⧸ N, H¹(N, C))` and `H⁴(G ⧸ N, C ^ N)`, so `F³H⁴(G, C) = 0` when `C` is `p`-primary torsion
and `cd_p(G ⧸ N) ≤ 2`.

The draft uses this in the proof of Lemma 5.4 (`lem:splitfactor`, splitglobal.tex l.541–543) for
the extension `1 → Δ → Π_v → G_k → 1`, `k` a finite extension of `ℚ_p`: "Both degree-two classes
have zero geometric degree, so their cup product in degree four uses only the middle edges.
Indeed they are in arithmetic filtration one, and filtration three vanishes."

Searched Mathlib and TauCeti for the Hochschild–Serre spectral sequence, its filtration, and
cup products of inflated classes with classes restricting to zero: TauCeti has the five-term
sequence (`Foundations/HochschildSerre.lean` transports it), the compatibility of cup products
with inflation, restriction and coefficient maps in every degree (`TauCeti.TopPairing.cup_infl`,
`cup_res`, `cup_coeffMap`), with connecting maps only in total degree at most two
(`Cup/ConnectingMap.lean`), and the dimension shift through `Coind_1^G`
(`TauCeti.ContCohomology.dimensionShiftIso`); neither has the spectral sequence.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti Foundations.HochschildSerre

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal]
  {A B C : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [DistribMulAction G C] [ContinuousSMul G C]

/-- **Standard result.** Let `N` be a closed normal subgroup of a profinite group `G` with
`cd_p(G ⧸ N) ≤ 2`, and let `P : A × B → C` be a pairing of discrete `G`-modules with `C`
`p`-primary torsion. If `a ∈ H²(G, A)` restricts to zero on `N` and `w ∈ H²(G ⧸ N, B ^ N)`,
then `a ⌣ inf(w) = 0` in `H⁴(G, C)`: the cup product lies in `F³H⁴(G, C)` for the
Hochschild–Serre filtration, which vanishes (see the module docstring). G. Hochschild and
J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134
(the spectral sequence and its multiplicative structure); J. Neukirch, A. Schmidt and
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, Ch. II, §4.

There is also a proof by dimension shifting, without the spectral sequence. Embed `A` into
`M = Coind_1^G A` by its orbit maps, with quotient `A'`. As `H²(G, M) = 0`, `a = δa'` for some
`a' ∈ H¹(G, A')` (`TauCeti.ContCohomology.dimensionShiftIso`). As `M` is also acyclic for `N`
(a continuous section of `G → G ⧸ N`, L. Ribes and P. Zalesskii, *Profinite Groups*, Prop. 2.2.2,
TauCeti's `exists_continuous_rightCosetFactorization`), `δ` is injective on `H¹(N, A')`, so
`res_N a' = 0` and `a' = inf(x')` for some `x' ∈ H¹(G ⧸ N, A' ^ N)` (`restriction_one_eq_zero_iff`).
The pairing extends to `M × B → Coind_1^G C`, `(f, y) ↦ (g ↦ P (f g) (g • y))`, which induces
`A' × B → C'` with `C' = Coind_1^G C ⧸ C`. By the compatibility of cup products with connecting
maps and with inflation (NSW (1.4.3), (1.5.3)), `a ⌣ inf(w) = δ(a' ⌣ inf(w)) = δ(inf(x' ⌣ w))`,
and `x' ⌣ w ∈ H³(G ⧸ N, C' ^ N) = 0` since `C'` is `p`-primary torsion. Searched Mathlib and
TauCeti for a Lean proof, see the module docstring: TauCeti has the inputs other than the
connecting maps of cup products in degree four and the acyclicity of `Coind_1^G A` for `N`. -/
theorem cup_inflation_eq_zero_of_restriction_eq_zero (hN : IsClosed (N : Set G)) (p : ℕ)
    (hcd : CohomologicalDimensionLE.{0} p (G ⧸ N) 2) (hC : IsPPrimaryTorsion p C)
    (P : TopPairing (ofDiscreteModule ℤ G A) (ofDiscreteModule ℤ G B) (ofDiscreteModule ℤ G C))
    (a : continuousCohomology 2 (ofDiscreteModule ℤ G A)) (ha : restriction G A N 2 a = 0)
    (w : continuousCohomology 2 (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B))) :
    P.cup 2 2 a (inflation G B N 2 w) = 0 := by
  sorry

end SectionConjecture.Standard
