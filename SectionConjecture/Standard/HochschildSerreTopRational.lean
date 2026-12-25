import SectionConjecture.Standard.HochschildSerreEdgeRational

/-!
# The top corner of the Hochschild–Serre spectral sequence, rationally

Let `1 → N → G → Q → 1` be an extension of profinite groups with `cd_p Q ≤ 2` and `cd_p N ≤ 2`,
and `M` a finite dimensional continuous `ℚ_p`-representation of `G`. In the Hochschild–Serre
spectral sequence `E₂^{ab} = H^a(Q, H^b(N, M)) ⇒ H^{a+b}(G, M)` only `E₂^{2,2}` survives in total
degree four, so `H⁴(G, M) ≅ H²(Q, H²(N, M))`
(`nonempty_linearEquiv_continuousCohomology_two_add_two`).

The draft uses this for `1 → Δ_U → U → G_L → 1`, `U` open in the local group `Π_v` (draft §5,
splitglobal.tex l.331–334, "Only bidegree `(2,2)` occurs"), in `nonempty_linearEquiv_H4_twistOpen`
(`PartI/LocalPDOpen.lean`).
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

/-- **Standard result.** The top corner of the Hochschild–Serre spectral sequence, for
`ℚ_p`-coefficients, when `cd_p Q ≤ 2` and `cd_p N ≤ 2`. Let `1 → N → G → Q → 1` be an extension
of profinite groups, given by a continuous surjection `f : G → Q` and an injective continuous
`j : N → G` with image `ker f`, such that `N` and `Q` have finite cohomology with finite discrete
`p`-primary coefficients, `cd_p Q ≤ 2` and `cd_p N ≤ 2`. Let `M` be a finite dimensional
continuous `ℚ_p`-representation of `G`, `W` a finite dimensional continuous representation of
`Q`, and `e : H²(N, M) ≅ W` a linear isomorphism taking the conjugation action of `g ∈ G`
(`conjAction`) to the action of `f g`. Then `H⁴(G, M) ≅ H²(Q, W)`.

In the Hochschild–Serre spectral sequence `E₂^{ab} = H^a(Q, H^b(N, M)) ⇒ H^{a+b}(G, M)` the terms
with `a ≥ 3` vanish, as `cd_p Q ≤ 2`, and so do those with `b ≥ 3`, as `cd_p N ≤ 2`: for a stable
lattice `T`, `H^c(-, T/p^m) = 0` for `c ≥ 3` and the groups in degree two are finite, so
`H^c(-, T) = lim H^c(-, T/p^m) = 0` and `H^c(-, T) ⊗ ℚ = 0` (J. Tate, *Relations between `K₂` and
Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2). In total degree four only `E₂^{2,2}`
is left, and every differential into or out of it starts or ends at a zero term, so
`H⁴(G, M) = E_∞^{2,2} = E₂^{2,2} = H²(Q, H²(N, M)) ≅ H²(Q, W)`; a linear isomorphism of finite
dimensional Hausdorff `ℚ_p`-vector spaces is a homeomorphism. G. Hochschild and J.-P. Serre,
*Cohomology of group extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134; J. Neukirch,
A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Theorem 2.4.1 (the spectral sequence; Proposition 3.3.8, `cd_p G ≤ cd_p N + cd_p Q`, is read off
the same vanishing) and Corollary 2.7.6 (continuous cohomology with coefficients `lim T/p^m` is
the limit of the cohomology of the `T/p^m` when these groups are finite); U. Jannsen, *Continuous
étale cohomology*, Math. Ann. 280 (1988), 207–245, §2–3 (the Hochschild–Serre spectral sequence
for continuous cohomology).

Searched Mathlib, TauCeti and openai/math for a Lean proof: Mathlib has no spectral sequence for
group cohomology; TauCeti has the five-term exact sequence for discrete modules; the project
proves `cd_p G ≤ cd_p N + cd_p Q` by dimension shifting
(`Foundations.CohomologicalDimensionLE.of_normal`), which gives no information on `H⁴` itself
for `ℚ_p`-coefficients; the Hochschild–Serre material of openai/math is about étale cohomology
of schemes. This needs further decomposition. -/
theorem nonempty_linearEquiv_continuousCohomology_two_add_two
    {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
    (hjf : (j : N →* G).range = (f : G →* Q).ker) (p : ℕ) [Fact p.Prime]
    (hNfin : ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction N A] [ContinuousSMul N A] [Finite A] (m : ℕ),
      (∀ x : A, p ^ m • x = 0) → ∀ b : ℕ, Finite (continuousCohomology b (ofDiscreteModule ℤ N A)))
    (hQfin : ∀ (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction Q B] [ContinuousSMul Q B] [Finite B] (m : ℕ),
      (∀ x : B, p ^ m • x = 0) → ∀ a : ℕ, Finite (continuousCohomology a (ofDiscreteModule ℤ Q B)))
    (hcdQ : CohomologicalDimensionLE.{0} p Q 2) (hcdN : CohomologicalDimensionLE.{0} p N 2)
    (M : TopRep.{0} ℚ_[p] G) [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (W : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    (hWc : Continuous fun x : Q × W.V ↦ W.ρ x.1 x.2)
    (e : continuousCohomology 2 (TopRep.res (j : N →* G) M) ≃ₗ[ℚ_[p]] W.V)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 2 (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα 2).hom x) = W.ρ (f g) (e x)) :
    Nonempty (continuousCohomology (2 + 2) M ≃ₗ[ℚ_[p]] continuousCohomology 2 W) := by
  sorry

end SectionConjecture.Standard
