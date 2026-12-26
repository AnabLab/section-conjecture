import SectionConjecture.Standard.HochschildSerreEdgeRational.Conjugation
import SectionConjecture.Standard.HochschildSerreMiddleCup.Assembly
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology

/-!
# The middle piece of the Hochschild–Serre filtration in degree two, with cup products

Let `1 → N → G → Q → 1` be an extension of profinite groups with `cd_p N ≤ 2` and `cd_p Q ≤ 2`,
and `M` a finite dimensional continuous `ℚ_p`-representation of `G`. In the Hochschild–Serre
spectral sequence `E₂^{ab} = H^a(Q, H^b(N, M)) ⇒ H^{a+b}(G, M)`, the kernel `F¹` of restriction
`H²(G, M) → H²(N, M)` and the image `F²` of inflation `H²(Q, M^N) → H²(G, M)` have quotient
`F¹/F² = E₂^{1,1} = H¹(Q, H¹(N, M))` (`nonempty_linearEquiv_ker_restriction_quotient`,
`Standard/HochschildSerreMiddleRational.lean`). The spectral sequence is multiplicative, so the cup
product `F¹ × F¹ → H⁴(G, M₂)` along a pairing `M × M → M₂` is computed on `E₂^{1,1}`: it is the
cup product of `Q` along the cup product `H¹(N, M) × H¹(N, M) → H²(N, M₂)`, with values in
`E₂^{2,2} = H²(Q, H²(N, M₂)) = H⁴(G, M₂)`. So `F¹/F²` pairs nondegenerately as soon as
`H¹(Q, H¹(N, M))` does (`exists_cup_ne_zero_of_restriction_eq_zero`).

The draft uses this for `1 → Δ_U → U → G_L → 1`, `U` open in the local group `Π_v` (draft §5,
splitglobal.tex l.339–346, "The middle piece is `H¹(L_{j,w}, V_p J_n)` with its local Tate
pairing"), in `exists_cup_ne_zero_of_resGeomTwist_eq_zero` (`PartI/LocalPDOpen.lean`).
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

-- The proof needs files in which `CategoryTheory.catToReflQuiver` is an instance. With it, `⟶` in
-- the statement would elaborate through `ReflQuiver.toQuiver`, and not as it does on `main`.
attribute [-instance] CategoryTheory.catToReflQuiver in
set_option linter.unusedVariables false in
/-- **Standard result.** The middle graded piece of the Hochschild–Serre filtration in degree two
pairs nondegenerately when `E₂^{1,1}` does, for `ℚ_p`-coefficients. Let `1 → N → G → Q → 1` be an
extension of profinite groups, given by a continuous surjection `f : G → Q` and an injective
continuous `j : N → G` with image `ker f`, such that `N` and `Q` have finite cohomology with
finite discrete `p`-primary coefficients, `cd_p Q ≤ 2` and `cd_p N ≤ 2`. Let `M`, `M₂` be finite
dimensional continuous `ℚ_p`-representations of `G`, `P : M × M → M₂` an equivariant pairing, and
`M₀` a finite dimensional representation of `Q` with an injective map `i : M₀ → M`, equivariant
along `f`, onto the invariants `M^N`. Suppose that `H¹(N, M) ≅ W` and `H²(N, M₂) ≅ W₂` for
finite dimensional continuous representations `W`, `W₂` of `Q`, by linear isomorphisms `e`, `e₂`
taking the conjugation action of `g ∈ G` (`conjAction`) to the action of `f g`; that the cup
product `H¹(N, M) × H¹(N, M) → H²(N, M₂)` along `P` becomes an equivariant pairing
`B : W × W → W₂`; and that every nonzero class of `H¹(Q, W)` has nonzero cup product along `B`
with some class of `H¹(Q, W)`. Then a class `x ∈ H²(G, M)` that restricts to zero on
`N` and is not inflated from `H²(Q, M₀)` has `x ⌣ y ≠ 0` in `H⁴(G, M₂)` for some `y ∈ H²(G, M)`
that restricts to zero on `N`.

In the Hochschild–Serre spectral sequence `E₂^{ab} = H^a(Q, H^b(N, -)) ⇒ H^{a+b}(G, -)`, the
kernel `F¹` of restriction and the image `F²` of inflation are the filtration steps of
`H²(G, M)`, and `F¹/F² = E_∞^{1,1} = E₂^{1,1} = H¹(Q, W)`: no differential arrives at `E^{1,1}`,
and those leaving it land in `E₂^{3,0} = H³(Q, M^N) = 0`. The spectral sequence is multiplicative:
`F¹ ⌣ F¹ ⊆ F²H⁴(G, M₂)`, and the induced product `E_∞^{1,1} × E_∞^{1,1} → E_∞^{2,2}` is, up to
sign, the cup product of `Q` along `B`. Finally `E_∞^{2,2} = E₂^{2,2} = H²(Q, W₂)`: the
differentials arriving at `E^{2,2}` start at `E₂^{0,3} = H⁰(Q, H³(N, M₂)) = 0`, and those leaving
it land in `E₂^{4,1} = 0`. So the image `x̄ ∈ H¹(Q, W)` of `x` is nonzero, some `ȳ` has
`x̄ ⌣ ȳ ≠ 0`, and any lift `y ∈ F¹` of `ȳ` has `x ⌣ y ≠ 0`. The rational groups `H³` vanish
because `cd_p ≤ 2`, and the spectral sequence for `ℚ_p`-coefficients is the limit of those of
`T/p^m` for a `G`-stable lattice `T`, as in `nonempty_linearEquiv_ker_restriction_quotient`,
which is the identification `F¹/F² ≅ H¹(Q, W)` without the products.
G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74
(1953), 110–134 (the spectral sequence and its multiplicative structure); J. Neukirch,
A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Theorem 2.4.1 and Corollary 2.7.6; U. Jannsen, *Continuous étale cohomology*, Math. Ann. 280
(1988), 207–245, §2–3; J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36
(1976), 257–274, §2.

Searched Mathlib, TauCeti and openai/math for a Lean proof. Mathlib has no spectral sequence for
group cohomology. TauCeti has cup products of continuous cohomology (`TopPairing.cup`) and the
five-term exact sequence for discrete modules, but no Hochschild–Serre spectral sequence or its
products.

Proof: from `MiddleCup.exists_cup_ne_zero`, which shifts dimensions with the coinduced modules
`C(G, -)` instead of using the spectral sequence. With `M₁ = C(G, M) ⧸ M`, the edge map
`F¹ → H¹(Q, W)` is induced by the connecting map `M₁ᴺ → H¹(N, M)`, and the product of `F¹` with
itself becomes a cup product `H¹(Q, M₁ᴺ) × H¹(Q, M₁ᴺ) → H²(Q, (M₂)₂ᴺ)`, which the double connecting
map `(M₂)₂ᴺ → H²(N, M₂)` takes to the cup product along `B`. The only inputs on cohomological
dimension are `H³(Q, M^N) = 0` and `H³(N, M₂) = 0`; `hNfin`, `hQfin` and `hW₂c` are not used. -/
theorem exists_cup_ne_zero_of_restriction_eq_zero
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
    (M M₂ : TopRep.{0} ℚ_[p] G) [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
    [FiniteDimensional ℚ_[p] M₂.V] [T2Space M₂.V]
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (hM₂ : Continuous fun x : G × M₂.V ↦ M₂.ρ x.1 x.2)
    (M₀ : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] M₀.V] [T2Space M₀.V]
    (i : TopRep.res (f : G →* Q) M₀ ⟶ M) (hi : Function.Injective i.hom)
    (hiN : ∀ m : M.V, (∀ n : N, M.ρ (j n) m = m) → ∃ m₀, i.hom m₀ = m) (P : TopPairing M M M₂)
    (W W₂ : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    [FiniteDimensional ℚ_[p] W₂.V] [T2Space W₂.V]
    (hWc : Continuous fun x : Q × W.V ↦ W.ρ x.1 x.2)
    (hW₂c : Continuous fun x : Q × W₂.V ↦ W₂.ρ x.1 x.2)
    (e : continuousCohomology 1 (TopRep.res (j : N →* G) M) ≃ₗ[ℚ_[p]] W.V)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 1 (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα 1).hom x) = W.ρ (f g) (e x))
    (e₂ : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) M₂) ≃ₗ[ℚ_[p]] W₂.V)
    (he₂ : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) M₂)),
      e₂ ((conjAction j M₂ g α hα (1 + 1)).hom x) = W₂.ρ (f g) (e₂ x))
    (B : TopPairing W W W₂)
    (hB : ∀ a b, e₂ ((P.res (j : N →* G)).cup 1 1 a b) = B.bil (e a) (e b))
    (hnd : ∀ a : continuousCohomology 1 W, a ≠ 0 → ∃ b, B.cup 1 1 a b ≠ 0)
    (x : continuousCohomology 2 M)
    (hx : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom x = 0)
    (hxi : x ∉ LinearMap.range (ContinuousCohomology.map f i 2).hom.toLinearMap) :
    ∃ y : continuousCohomology 2 M,
      (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom y = 0 ∧
        P.cup 2 2 x y ≠ 0 :=
  MiddleCup.exists_cup_ne_zero f hf j hj hjf hcdQ hcdN M M₂ hM hM₂ M₀ i hi hiN P W W₂ hWc e he e₂
    he₂ B hB hnd x hx hxi

end SectionConjecture.Standard
