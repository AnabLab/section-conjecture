import SectionConjecture.Standard.HochschildSerreEdgeRational.Conjugation
import SectionConjecture.Standard.HochschildSerreMiddleRational.Assembly
import SectionConjecture.Standard.HochschildSerreMiddleRational.ThreeVanishing

/-!
# The middle graded piece of `H²` in the Hochschild–Serre filtration, rationally

Let `1 → N → G → Q → 1` be an extension of profinite groups and `M` a finite dimensional
continuous `ℚ_p`-representation of `G`. The Hochschild–Serre filtration
`F² ⊆ F¹ ⊆ H²(G, M)` has `F¹` the kernel of restriction to `N` and `F²` the image of inflation
from `H²(Q, M^N)`. Its middle graded piece `F¹/F²` is `E_∞^{1,1}`, the kernel of
`d₂ : E₂^{1,1} = H¹(Q, H¹(N, M)) → E₂^{3,0} = H³(Q, M^N)`, as no differential reaches
`E^{1,1}`. So `F¹/F² ≅ H¹(Q, H¹(N, M))` when `cd_p Q ≤ 2`
(`nonempty_linearEquiv_ker_restriction_quotient`).

The draft uses this for `1 → Δ_U → U → G_L → 1`, `U` open in the local group `Π_v` (draft §5,
splitglobal.tex l.340, "The middle piece is `H¹(L_{j,w}, V_p J_n)`"), in
`finrank_ker_resGeomTwist_quotient` (`PartI/LocalGradedPieces.lean`). The degree-two map
`H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))` of `Foundations/HochschildSerreEdge.lean`, with its kernel and
its surjectivity (`Foundations/HochschildSerreSurjective.lean`), is this statement for discrete
coefficients. The proof repeats that construction for coefficients in `M`, in
`HochschildSerreMiddleRational/Cochains.lean`, with `H³(Q, M^N) = 0` from
`HochschildSerreMiddleRational/ThreeVanishing.lean`.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

-- The proof needs files in which `CategoryTheory.catToReflQuiver` is an instance. With it, `⟶` in
-- the statement would elaborate through `ReflQuiver.toQuiver`, and not as it does on `main`.
attribute [-instance] CategoryTheory.catToReflQuiver in
set_option linter.unusedVariables false in
/-- **Standard result.** The middle graded piece of the Hochschild–Serre filtration of `H²`, for
`ℚ_p`-coefficients, when `cd_p Q ≤ 2`. Let `1 → N → G → Q → 1` be an extension of profinite
groups, given by a continuous surjection `f : G → Q` and an injective continuous `j : N → G` with
image `ker f`, such that `N` and `Q` have finite cohomology with finite discrete `p`-primary
coefficients and `cd_p Q ≤ 2`. Let `M` be a finite dimensional continuous `ℚ_p`-representation of
`G`, and `M₀` a finite dimensional representation of `Q` with an injective map `i : M₀ → M`,
equivariant along `f`, onto the invariants `M^N`. Let `W` be a finite dimensional continuous
representation of `Q` and `e : H¹(N, M) ≅ W` a linear isomorphism taking the conjugation action
of `g ∈ G` (`conjAction`) to the action of `f g`. Then the kernel `F¹` of restriction
`H²(G, M) → H²(N, M)`, modulo the image `F²` of inflation `H²(Q, M₀) → H²(G, M)` (which lies in
`F¹`), is isomorphic to `H¹(Q, W)`.

In the Hochschild–Serre spectral sequence `E₂^{ab} = H^a(Q, H^b(N, M)) ⇒ H^{a+b}(G, M)`, the
filtration of `H²(G, M)` has `F¹ = ker(H²(G, M) → E_∞^{0,2} ⊆ H²(N, M))`, the kernel of
restriction, and `F² = E_∞^{2,0}`, the image of inflation from `E₂^{2,0} = H²(Q, M^N)`. So
`F¹/F² = E_∞^{1,1}`. The only differential into `E^{1,1}` starts at `E^{-1,2} = 0`, and the only
one out of it is `d₂ : E₂^{1,1} → E₂^{3,0} = H³(Q, M^N)`, which vanishes since `cd_p Q ≤ 2`: for
a `Q`-stable lattice `T` of `M^N`, `H³(Q, T/p^m) = 0` and the groups `H²(Q, T/p^m)` are finite,
so `H³(Q, T) = lim H³(Q, T/p^m) = 0` and `H³(Q, M^N) = H³(Q, T) ⊗ ℚ = 0` (J. Tate, *Relations
between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2). Hence
`F¹/F² ≅ E₂^{1,1} = H¹(Q, H¹(N, M)) ≅ H¹(Q, W)`; a linear isomorphism of finite dimensional
Hausdorff `ℚ_p`-vector spaces is a homeomorphism. For `ℚ_p`-coefficients the spectral sequence is
that of the inverse system `(T/p^m)` for a `G`-stable lattice `T` of `M`, tensored with `ℚ`: the
finiteness of the cohomology of `N` and `Q` with these coefficients makes the inverse limits
exact and identifies the terms with continuous cochain cohomology. G. Hochschild and J.-P. Serre,
*Cohomology of group extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134; J. Neukirch,
A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, Theorem 2.4.1
(the spectral sequence and its edge maps) and Corollary 2.7.6 (continuous cohomology with
coefficients `lim T/p^m` is the limit of the cohomology of the `T/p^m` when these groups are
finite); U. Jannsen, *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §2–3 (the
Hochschild–Serre spectral sequence for continuous cohomology).

The proof here does not pass through a lattice of `M`: it carries out the cochain construction of
Hochschild and Serre directly with coefficients in `M`
(`HochschildSerreMiddle.nonempty_linearEquiv_of_three`). The space of continuous one-cocycles
`N → M` is finite dimensional, being an extension of `H¹(N, M) ≅ W` by a quotient of `M`, so all the
choices in the construction can be made linearly and hence continuously. The only input from finite
coefficients is `H³(Q, M^N) = 0` (`exists_continuous_coboundaryTwo_eq_of_padic`). The finiteness
hypotheses `hNfin` and `hQfin` are not needed for this argument. -/
theorem nonempty_linearEquiv_ker_restriction_quotient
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
    (hcd : CohomologicalDimensionLE.{0} p Q 2)
    (M : TopRep.{0} ℚ_[p] G) [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (M₀ : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] M₀.V] [T2Space M₀.V]
    (i : TopRep.res (f : G →* Q) M₀ ⟶ M) (hi : Function.Injective i.hom)
    (hiN : ∀ m : M.V, (∀ n : N, M.ρ (j n) m = m) → ∃ m₀, i.hom m₀ = m)
    (W : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    (hWc : Continuous fun x : Q × W.V ↦ W.ρ x.1 x.2)
    (e : continuousCohomology 1 (TopRep.res (j : N →* G) M) ≃ₗ[ℚ_[p]] W.V)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 1 (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα 1).hom x) = W.ρ (f g) (e x)) :
    Nonempty ((LinearMap.ker
        (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom.toLinearMap ⧸
      (LinearMap.range (ContinuousCohomology.map f i 2).hom.toLinearMap).comap (LinearMap.ker
        (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom.toLinearMap).subtype)
      ≃ₗ[ℚ_[p]] continuousCohomology 1 W) := by
  have hiN' : ∀ m : M.V, (∀ n ∈ (f : G →* Q).ker, M.ρ n m = m) → ∃ m₀, i.hom m₀ = m :=
    fun m hm ↦ hiN m fun n ↦ hm (j n) (hjf.le ⟨n, rfl⟩)
  refine HochschildSerreMiddle.nonempty_linearEquiv_of_three hM hi hiN' hf hj hjf hWc e he
    fun z hz hzc ↦ ?_
  let := M₀.distribMulAction
  have := M₀.smulCommClass
  have : ContinuousSMul Q M₀.V := ⟨HochschildSerreMiddle.continuous_action₀ hM hi hf⟩
  exact exists_continuous_coboundaryTwo_eq_of_padic hcd z hz hzc

end SectionConjecture.Standard
