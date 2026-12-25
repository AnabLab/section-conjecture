import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic

/-!
# Restriction to the kernel in degree two is onto the invariants, rationally

Let `1 → N → G → Q → 1` be an extension of profinite groups and `M` a finite dimensional
continuous `ℚ_p`-representation of `G`. In the Hochschild–Serre spectral sequence
`E₂^{ab} = H^a(Q, H^b(N, M)) ⇒ H^{a+b}(G, M)`, restriction `H²(G, M) → H²(N, M)` is the edge map
onto `E_∞^{0,2} ⊆ E₂^{0,2} = H²(N, M)^Q`. The differentials leaving `E^{0,2}` land in
`E₂^{2,1} = H²(Q, H¹(N, M))` and in a quotient of `E₂^{3,0} = H³(Q, M^N)`. So restriction is onto
the invariants when `H²(Q, H¹(N, M)) = 0` and `cd_p Q ≤ 2`
(`exists_restriction_eq_of_forall_conjAction_eq`).

The draft uses this for `1 → Δ_U → U → G_L → 1`, `U` open in the local group `Π_v` (draft §5,
splitglobal.tex l.344–346, "Thus the possible differentials affecting the outside pieces
vanish"), in `exists_resGeomTwist_ne_zero` (`PartI/LocalPDOpen.lean`).

* `conjResHom`, `conjAction`: the conjugation action `g_*` of `g ∈ G` on `Hⁿ(N, M)`, for `N` given
  by an injective `j : N → G` with normal image.
* `exists_restriction_eq_of_forall_conjAction_eq` (`sorry`): the standard result.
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

/-- **Standard result.** Restriction to the kernel in degree two is onto the invariants, for
`ℚ_p`-coefficients, when `H²(Q, H¹(N, M)) = 0` and `cd_p Q ≤ 2`. Let `1 → N → G → Q → 1` be an
extension of profinite groups, given by a continuous surjection `f : G → Q` and an injective
continuous `j : N → G` with image `ker f`, such that `N` and `Q` have finite cohomology with
finite discrete `p`-primary coefficients and `cd_p Q ≤ 2`. Let `M` be a finite dimensional
continuous `ℚ_p`-representation of `G`. Suppose that `H²(Q, H¹(N, M)) = 0`, in the form: there
are a finite dimensional continuous representation `W` of `Q` with `H²(Q, W) = 0` and a linear
isomorphism `e : H¹(N, M) ≅ W` taking the conjugation action of `g ∈ G` (`conjAction`) to the
action of `f g`. Then every class of `H²(N, M)` fixed by the conjugation action of `G` is the
restriction of a class of `H²(G, M)`.

In the Hochschild–Serre spectral sequence `E₂^{ab} = H^a(Q, H^b(N, M)) ⇒ H^{a+b}(G, M)`, whose edge
map `H²(G, M) → E₂^{0,2} = H²(N, M)^Q` is restriction, the image of restriction is `E_∞^{0,2}`, the
common kernel of `d₂ : E₂^{0,2} → E₂^{2,1} = H²(Q, H¹(N, M))` and `d₃ : E₃^{0,2} → E₃^{3,0}`, a
quotient of `H³(Q, M^N)`. The first target is `H²(Q, W) = 0`: a linear isomorphism of finite
dimensional Hausdorff `ℚ_p`-vector spaces is a homeomorphism. The second vanishes since
`cd_p Q ≤ 2`: for a `Q`-stable lattice `T` of `M^N`, `H³(Q, T/p^m) = 0` and the groups
`H²(Q, T/p^m)` are finite, so `H³(Q, T) = lim H³(Q, T/p^m) = 0` and `H³(Q, M^N) = H³(Q, T) ⊗ ℚ = 0`
(J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2).
For `ℚ_p`-coefficients the spectral sequence is that of the inverse system `(T/p^m)` for a
`G`-stable lattice `T` of `M`, tensored with `ℚ`: the finiteness of the cohomology of `N` and `Q`
with these coefficients makes the inverse limits exact and identifies the terms with continuous
cochain cohomology. G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer.
Math. Soc. 74 (1953), 110–134; J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number
Fields*, 2nd ed., Springer, 2008, Theorem 2.4.1 (the spectral sequence and its edge maps) and
Corollary 2.7.6 (continuous cohomology with coefficients `lim T/p^m` is the limit of the
cohomology of the `T/p^m` when these groups are finite); U. Jannsen,
*Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §2–3 (the Hochschild–Serre
spectral sequence for continuous cohomology).

Searched Mathlib, TauCeti and openai/math for a Lean proof. Mathlib has no spectral sequence for
group cohomology. TauCeti has the five-term exact sequence for discrete modules (transported in
`Foundations/HochschildSerre.lean`), and the project has the degree-two map
`H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))` (`Foundations/HochschildSerreEdge.lean`), both for discrete
coefficients only. The Hochschild–Serre material of openai/math is about étale cohomology of
schemes. This needs further decomposition. -/
theorem exists_restriction_eq_of_forall_conjAction_eq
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
    (W : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    (hWc : Continuous fun x : Q × W.V ↦ W.ρ x.1 x.2)
    (e : continuousCohomology 1 (TopRep.res (j : N →* G) M) ≃ₗ[ℚ_[p]] W.V)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 1 (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα 1).hom x) = W.ρ (f g) (e x))
    (hW : Subsingleton (continuousCohomology 2 W))
    (x : continuousCohomology 2 (TopRep.res (j : N →* G) M))
    (hx : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g),
      (conjAction j M g α hα 2).hom x = x) :
    ∃ y : continuousCohomology 2 M,
      (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom y = x := by
  sorry

end SectionConjecture.Standard
