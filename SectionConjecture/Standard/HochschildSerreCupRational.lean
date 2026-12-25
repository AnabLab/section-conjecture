import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import SectionConjecture.Foundations.RationalCupShift
import SectionConjecture.Standard.LocalGaloisCohomology

/-!
# Filtration three vanishes over a quotient of cohomological dimension two, rationally

The `ℚ_p`-version of `Standard.cup_inflation_eq_zero_of_restriction_eq_zero`
(`HochschildSerreCup.lean`), for an extension `1 → N → G → Q → 1` of profinite groups and
finite dimensional continuous `ℚ_p`-representations: a class inflated from `H²(Q, -)` and a class
restricting to zero on `N` have zero cup product in `H⁴(G, -)` when `cd_p Q ≤ 2`.

The draft uses it for `1 → Δ → Π_v → G_k → 1`, `k` a finite extension of `ℚ_p`, with the
coefficients `ℚ_p[Γ/P](1)` (draft §5, splitglobal.tex l.331–346, "Only bidegree `(2,2)` occurs"),
in `cup_inflH2_eq_zero` (`PartI/GlobalImageLocal.lean`).

* `rat_cup_inflation_eq_zero_of_restriction_eq_zero`: the general statement, by the dimension
  shift of `Foundations/RationalCupShift.lean`.
* `rat_cup_inflation_eq_zero_of_restriction_eq_zero_local`: the case `Q = G_k` for a finite
  extension `k` of `ℚ_ℓ`, where `cd_p G_k ≤ 2` (`local_cohomologicalDimensionAt_le_two`).
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

/-- **Standard result.** Let `1 → N → G → Q → 1` be an extension of profinite groups, given by a
continuous surjection `f : G → Q` and an injective continuous `j : N → G` with image `ker f`,
and let `cd_p Q ≤ 2`. Let `μ : B × A → C` be a pairing of continuous `ℚ_p`-representations of
`G`, with `A` and `C` finite dimensional, and `φ : B₀ → B` a map from a finite dimensional
representation `B₀` of `Q`, viewed on `G` through `f`. The groups act continuously: the action
maps `G × A → A`, `Q × B₀ → B₀` and `G × C → C` are continuous (`hA`, `hB₀`, `hC`). If
`a ∈ H²(G, A)` restricts to zero on `N` and `w ∈ H²(Q, B₀)`, then `infl(w) ⌣ a = 0` in
`H⁴(G, C)`. Without the continuity of `A` the statement is false, because restriction to `N` can
see more vectors than `G` does (#1703).

In the Hochschild–Serre filtration `infl(w) ∈ F²H²` and `a ∈ F¹H²`, and the filtration is
multiplicative, so `infl(w) ⌣ a ∈ F³H⁴(G, C)`, whose graded pieces are subquotients of
`H³(Q, H¹(N, C))` and `H⁴(Q, C^N)`; these vanish since `cd_p Q ≤ 2`. G. Hochschild and
J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134;
J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Ch. II, §4 (the spectral sequence and its products) and Ch. II, §7 (continuous cohomology with
coefficients `lim T/p^m` and `T ⊗ ℚ_p`); U. Jannsen, *Continuous étale cohomology*, Math. Ann.
280 (1988), 207–245, §2–3 (the Hochschild–Serre spectral sequence for continuous cohomology).

A proof without the spectral sequence is the dimension shift of
`Standard.cup_inflation_eq_zero_of_restriction_eq_zero` with `Coind = C(G, A)`, which is split
from `A` as a topological vector space (evaluation at `1`) and acyclic for `G` and for `N`. The
one new input is `H³(Q, M) = 0` for the `ℚ_p`-Banach representation `M = (C(G, C)/C)^N`: for a
`Q`-stable unit ball `M°`, `H³(Q, M°/p^m) = 0` and the maps `H²(Q, M°/p^{m+1}) → H²(Q, M°/p^m)`
are onto (as `H³(Q, M°/p) = 0`), so `lim¹` vanishes and `H³(Q, M°) = lim H³(Q, M°/p^m) = 0`
(J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2,
Proposition 2.2), and `H³(Q, M) = H³(Q, M°) ⊗ ℚ` as `Q` is compact.

Searched Mathlib and TauCeti for the Hochschild–Serre spectral sequence or filtration with
non-discrete coefficients and for cup products of inflated classes with classes restricting to
zero: neither has them (see the module docstring of `HochschildSerreCup.lean`), and
`Standard.cup_inflation_eq_zero_of_restriction_eq_zero` is for discrete `p`-primary torsion
modules only.
Proof: from `Foundations.ContinuousCoinduction.cup_inflation_eq_zero_of_finiteDimensional`. -/
theorem rat_cup_inflation_eq_zero_of_restriction_eq_zero
    {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
    (hjf : (j : N →* G).range = (f : G →* Q).ker)
    (p : ℕ) [Fact p.Prime] (hcd : CohomologicalDimensionLE.{0} p Q 2)
    {A B C : TopRep.{0} ℚ_[p] G} [FiniteDimensional ℚ_[p] A.V] [T2Space A.V]
    [FiniteDimensional ℚ_[p] C.V] [T2Space C.V]
    (hA : Continuous fun x : G × A.V ↦ A.ρ x.1 x.2) (hC : Continuous fun x : G × C.V ↦ C.ρ x.1 x.2)
    (B₀ : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] B₀.V] [T2Space B₀.V]
    (hB₀ : Continuous fun x : Q × B₀.V ↦ B₀.ρ x.1 x.2)
    (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B A C)
    (w : continuousCohomology 2 B₀) (a : continuousCohomology 2 A)
    (ha : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2).hom a = 0) :
    μ.cup 2 2 ((ContinuousCohomology.map f φ 2).hom w) a = 0 :=
  Foundations.ContinuousCoinduction.cup_inflation_eq_zero_of_finiteDimensional f hf j hj hjf p hcd
    hA hC B₀ φ μ w a ha

/-- `rat_cup_inflation_eq_zero_of_restriction_eq_zero` for `Q = G_k`, the absolute Galois group
of a finite extension `k` of `ℚ_ℓ`, which has `cd_p G_k ≤ 2` for every prime `p`
(`local_cohomologicalDimensionAt_le_two`). As there, the groups act continuously: `G` on `A` and
`C`, and `G_k` on `B₀` (`hA`, `hC`, `hB₀`). Without the continuity of `A` the statement is false,
because restriction to `N` can see more vectors than `G` does (#1703). -/
theorem rat_cup_inflation_eq_zero_of_restriction_eq_zero_local (ℓ : ℕ) [Fact ℓ.Prime]
    (k : Type) [Field k] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k]
    {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (f : G →ₜ* Field.absoluteGaloisGroup k) (hf : Function.Surjective f) (j : N →ₜ* G)
    (hj : Function.Injective j)
    (hjf : (j : N →* G).range = (f : G →* Field.absoluteGaloisGroup k).ker)
    (p : ℕ) [Fact p.Prime]
    {A B C : TopRep.{0} ℚ_[p] G} [FiniteDimensional ℚ_[p] A.V] [T2Space A.V]
    [FiniteDimensional ℚ_[p] C.V] [T2Space C.V]
    (hA : Continuous fun x : G × A.V ↦ A.ρ x.1 x.2) (hC : Continuous fun x : G × C.V ↦ C.ρ x.1 x.2)
    (B₀ : TopRep.{0} ℚ_[p] (Field.absoluteGaloisGroup k)) [FiniteDimensional ℚ_[p] B₀.V]
    [T2Space B₀.V] (hB₀ : Continuous fun x : Field.absoluteGaloisGroup k × B₀.V ↦ B₀.ρ x.1 x.2)
    (φ : TopRep.res (f : G →* Field.absoluteGaloisGroup k) B₀ ⟶ B) (μ : TopPairing B A C)
    (w : continuousCohomology 2 B₀) (a : continuousCohomology 2 A)
    (ha : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2).hom a = 0) :
    μ.cup 2 2 ((ContinuousCohomology.map f φ 2).hom w) a = 0 := by
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  have hcd : CohomologicalDimensionLE.{0} p (Field.absoluteGaloisGroup k) 2 := by
    let := TauCeti.finiteExtensionValuativeRel ℚ_[ℓ] k
    let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[ℓ] k
    have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] k
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
    exact (cohomologicalDimensionAt_le_iff p _ 2).mp (local_cohomologicalDimensionAt_le_two k p)
  exact rat_cup_inflation_eq_zero_of_restriction_eq_zero f hf j hj hjf p hcd hA hC B₀ hB₀ φ μ
    w a ha

end SectionConjecture.Standard
