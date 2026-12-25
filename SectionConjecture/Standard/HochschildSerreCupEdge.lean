import SectionConjecture.Foundations.HochschildSerreEdge
import SectionConjecture.Standard.HochschildSerreCupEdgeShift
import TauCeti.GroupTheory.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

/-!
# Cup products of Hochschild–Serre edge classes

For a closed normal subgroup `N` of a profinite group `G`, the map
`edge : H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))` of `Foundations/HochschildSerreEdge.lean` is the map
`F¹H² → E_∞^{1,1} ⊆ E₂^{1,1}` of the Hochschild–Serre spectral sequence. The spectral sequence is
multiplicative, so the cup product of two edge classes is the image of the cup product of the
classes in `E_∞^{2,2}`. When `N` has `p`-cohomological dimension at most `2`, `E_∞^{2,2}` is a
subgroup of `E₂^{2,2}`, and so a vanishing cup product in `H⁴(G)` forces the cup product of the
edge classes to vanish (`cup_edge_eq_zero_of_cup_eq_zero`).
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre

section Conj

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [N.Normal] (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M]

/-- The action of `g ∈ G` on `Hⁿ(N, M)`. -/
noncomputable def conjH (n : ℕ) (g : G) :
    continuousCohomology n (ofDiscreteModule ℤ N M) ⟶
      continuousCohomology n (ofDiscreteModule ℤ N M) :=
  _root_.ContinuousCohomology.map (N.inverseConjugationHom g)
    (ofDiscreteModulePair ((N.inverseConjugationHom g : N →ₜ* N) : N →* N)
      (DistribSMul.toAddMonoidHom M g).toIntLinearMap
      fun n m ↦ inverseConjugationHom_smul N g n m) n

/-- In degree `1`, `conjH` is the conjugation action `conj` of `HochschildSerre.lean`. -/
theorem conjH_one (g : G) : conjH N M 1 g = conj G M N g := rfl

end Conj

section CupEdge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {N : Subgroup G} [N.Normal]

/-- **Standard result.** Multiplicativity of the Hochschild–Serre spectral sequence in bidegrees
`(1, 1) × (1, 1) → (2, 2)`, in the case `H³(N, M'') = 0`.

Let `N` be a closed normal subgroup of a profinite group `G`, with `cd_p N ≤ 2`, let
`μ : M × M' → M''` be a pairing of discrete `G`-modules with `M''` `p`-primary torsion, and
let `x ∈ H²(G, M)`, `y ∈ H²(G, M')` restrict to `0` on `N`. Read the cup product
`H¹(N, M) × H¹(N, M') → H²(N, M'')` in `W` through a `G`-equivariant map `τ`, and let `β` be
the induced pairing on `C.V × C'.V`, where `C.V ≅ H¹(N, M)` and `C'.V ≅ H¹(N, M')` (`hβ`).
If `x ⌣ y = 0` in `H⁴(G, M'')`, then `edge x ⌣ edge y = 0` in `H²(G ⧸ N, W)`.

Proof in the literature: in the Hochschild–Serre spectral sequence
`E₂^{a,b} = H^a(G ⧸ N, H^b(N, -)) ⇒ H^{a+b}(G, -)`, the classes `x` and `y` lie in `F¹H²`,
with images `edge x`, `edge y` in `E_∞^{1,1} ⊆ E₂^{1,1}`. The spectral sequence is
multiplicative: the product `E₂^{1,1} × E₂^{1,1} → E₂^{2,2}` is, up to sign, the cup product
through `H¹(N, M) × H¹(N, M') → H²(N, M'')`, and the product of `E_∞` is induced by the cup
product on `H(G)` through the filtration. So `edge x ⌣ edge y` is, up to sign, the image of
`x ⌣ y ∈ F²H⁴` in `E_∞^{2,2}`. The differentials into `E_r^{2,2}` start at
`E_r^{2-r, r+1}`, which vanishes: for `r = 2` because `H³(N, M'') = 0` (`hcd`, `hM''`), and for
`r ≥ 3` because `2 - r < 0`. So `E_∞^{2,2}` is a subgroup of `E₂^{2,2}`, and
`edge x ⌣ edge y = 0` there. Apply `τ`.

References: G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math.
Soc. 74 (1953), 110–134, which constructs the spectral sequence of a group extension together
with its multiplicative structure; J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of
Number Fields*, 2nd ed., Springer, 2008, Thm. 2.4.1 (the spectral sequence for profinite
groups).

Lean search: Mathlib has abstract spectral sequences and spectral objects
(`Mathlib/Algebra/Homology/SpectralSequence/`, `SpectralObject/`) but no Hochschild–Serre
spectral sequence. TauCeti's `RepresentationTheory/Homological/ContCohomology/` (inflation,
restriction, cup products) has no spectral sequence. openai/math has a Hochschild–Serre sequence
only for étale cohomology (`OAI/AlgebraicGeometry/FunctionFieldBSD/EtaleCohomology/HS*.lean`),
without products. Issue #99 lists nothing on it. -/
theorem cup_edge_eq_zero_of_cup_eq_zero (hN : IsClosed (N : Set G)) (p : ℕ)
    (hcd : CohomologicalDimensionLE.{0} p N 2) (C C' : EdgeCoefficients G N) {M'' : Type}
    [AddCommGroup M''] [TopologicalSpace M''] [DiscreteTopology M''] [DistribMulAction G M'']
    [ContinuousSMul G M''] (hM'' : IsPPrimaryTorsion p M'')
    (μ : TopPairing (ofDiscreteModule ℤ G C.M) (ofDiscreteModule ℤ G C'.M)
      (ofDiscreteModule ℤ G M''))
    {W : Type} [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W]
    [DistribMulAction (G ⧸ N) W] [ContinuousSMul (G ⧸ N) W]
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ N M'') →+ W)
    (hτ : ∀ (g : G) z, τ (conjH N M'' 2 g z) = (g : G ⧸ N) • τ z)
    (β : TopPairing (ofDiscreteModule ℤ (G ⧸ N) C.V) (ofDiscreteModule ℤ (G ⧸ N) C'.V)
      (ofDiscreteModule ℤ (G ⧸ N) W))
    (hβ : ∀ a b, β.bil (C.e a) (C'.e b) = τ ((μ.res N.subtype).cup 1 1 a b))
    {x : continuousCohomology 2 (ofDiscreteModule ℤ G C.M)}
    {y : continuousCohomology 2 (ofDiscreteModule ℤ G C'.M)}
    (hx : restriction G C.M N 2 x = 0) (hy : restriction G C'.M N 2 y = 0)
    (hxy : μ.cup 2 2 x y = 0) :
    β.cup 1 1 (edge C x) (edge C' y) = 0 :=
  HochschildSerreCupEdgeShift.cup_edge_eq_zero hN p hcd C C' hM'' μ τ hτ β hβ hx hy hxy

end CupEdge

end SectionConjecture.Standard
