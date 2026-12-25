import SectionConjecture.Standard.PoitouTateSequence
import SectionConjecture.PartI.HermiteMinkowski
import SectionConjecture.Standard.FiniteRamification
import SectionConjecture.Standard.FiniteQuotientDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Invariants
import TauCeti.RingTheory.RootsOfUnity.Action
import TauCeti.Algebra.GroupAction.TypeTags

/-!
# Galois cohomology of finite modules over `G_{K,S}`

Finiteness and cohomological dimension for the Galois group `G_{K,S}` of the maximal extension
of a number field `K` unramified outside the places above a set `S` of rational primes
(`PartI.GalS`; the archimedean places are always allowed to ramify). The draft uses them in §5
(`sec:metrotower`): for the classes `eq:metroclasses` (splitglobal.tex l.163–171, "the only
possible outgoing target in degree three of `G_{K,S}` vanishes for odd `p` by cohomological
dimension and finiteness") and for the hypotheses of Lemma 5.2 `lem:approx` (l.289–295), citing
Neukirch–Schmidt–Wingberg `[nsw]`. These are items B9 (#591) and #622 of #557.

A finite discrete module is a `TopRep ℤ G` whose underlying group is finite and discrete, with a
jointly continuous action (`IsFiniteDiscreteRep`). For `G = G_k` with `k` a `p`-adic field this is
`IsFiniteDiscrete`. Cohomology is Mathlib's `continuousCohomology`. That every prime dividing
`#M` lies in `S` says that `#M` is a unit in the ring of `S`-integers.

All results are for modules of odd order, the only ones Theorem 5.1 needs: they are
`p`-primary for an odd prime `p`.

Degrees `0` and `1` are proved here: `H⁰` is a subgroup of `M`, and Hermite–Minkowski bounds the
affine actions encoding continuous 1-cocycles. Degree `2` and the vanishing for `n ≥ 3` are
consequences of Poitou–Tate duality, stated for finite `S` in `Standard/PoitouTateSequence.lean`
(`finite_continuousCohomology_two_galS`, `subsingleton_continuousCohomology_galS_of_three_le`).
For an arbitrary set `S`, every cohomology class comes from a finite quotient, and that quotient
factors through `G_{K,T}` for a finite `T ⊆ S`.

Searched Mathlib, TauCeti, openai/math, ClassFieldTheory and the other pinned dependencies for
restricted ramification, `G_S` and Poitou–Tate duality. TauCeti has finiteness and
cohomological dimension results for pro-`p` groups (`Topology/Algebra/Group/Profinite/ProP/`),
and nothing for `G_{K,S}`. No dependency has the finiteness of `H²(G_{K,S}, M)` or Poitou–Tate
duality.
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI

/-- A finite discrete module over a topological group `G`: finite, discrete, with a jointly
continuous action. -/
structure IsFiniteDiscreteRep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : TopRep.{0} ℤ G) : Prop where
  finite : Finite M
  discrete : DiscreteTopology M
  continuous_action : Continuous fun x : G × M ↦ M.ρ x.1 x.2

section LowDegrees

open TauCeti.ContCohomology Topology

/-- The zeroth continuous cohomology of a finite module is finite, by the
identification with invariants. -/
theorem finite_continuousCohomology_zero_of_finite {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : TopRep.{0} ℤ G) [Finite M] :
    Finite (continuousCohomology 0 M) :=
  Finite.of_injective _
    (ConcreteCategory.bijective_of_isIso (ContinuousCohomology.zeroIso M).hom).injective

section CocyclePermutation

variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]

private def cocyclePermutation (c : Z1 G A) : G →* Equiv.Perm A := by
  let f (g : G) (x : A) := g • x + (c : G → A) g
  have hc := (mem_Z1_iff.mp c.property).2
  have hmul (g h : G) (x : A) : f (g * h) x = f g (f h x) := by
    change (g * h) • x + (c : G → A) (g * h) = _
    rw [hc g h, mul_smul]
    change g • (h • x) + (g • (c : G → A) h + (c : G → A) g) =
      g • (h • x + (c : G → A) h) + (c : G → A) g
    rw [smul_add, add_assoc]
  have hone (x : A) : f 1 x = x := by
    simp [f, groupCohomology.map_one_of_isCocycle₁ hc]
  let σ (g : G) : Equiv.Perm A :=
    { toFun := f g
      invFun := f g⁻¹
      left_inv := fun x ↦ by rw [← hmul, inv_mul_cancel, hone]
      right_inv := fun x ↦ by rw [← hmul, mul_inv_cancel, hone] }
  exact
    { toFun := σ
      map_one' := Equiv.ext hone
      map_mul' := fun g h ↦ Equiv.ext (hmul g h) }

private theorem cocyclePermutation_apply (c : Z1 G A) (g : G) (x : A) :
    cocyclePermutation c g x = g • x + (c : G → A) g := rfl

end CocyclePermutation

attribute [local instance] TopRep.distribMulAction

/-- Degree one of draft §5's finiteness input (`lem:approx`). A continuous cocycle
is determined by its affine permutation action on the coefficient module evaluated at zero.
Hermite–Minkowski gives finitely many continuous homomorphisms into that finite group. -/
theorem finite_continuousCohomology_one_galS
    (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
    [IsAlgClosure K Kb] [CharZero Kb] (S : Finset ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) : Finite (continuousCohomology 1 M) := by
  let G := GalS K Kb S
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul G M.V := ⟨hM.continuous_action⟩
  let ev : Equiv.Perm M.V → (M.V → M.V) := fun σ ↦ σ
  let : TopologicalSpace (Equiv.Perm M.V) := TopologicalSpace.induced ev inferInstance
  have hev : IsEmbedding ev := ⟨⟨rfl⟩, fun _ _ h ↦ Equiv.ext (congrFun h)⟩
  let : DiscreteTopology (Equiv.Perm M.V) := hev.discreteTopology
  have : Finite {φ : G →* Equiv.Perm M.V // Continuous φ} :=
    Set.finite_coe_iff.mpr (finite_continuous_hom_galS (K := K) (Kb := Kb) S _)
  let F (c : Z1 G M.V) : {φ : G →* Equiv.Perm M.V // Continuous φ} :=
    ⟨cocyclePermutation c, hev.continuous_iff.mpr (continuous_pi fun x ↦ by
      change Continuous (fun g : G ↦ cocyclePermutation c g x)
      simp only [cocyclePermutation_apply]
      exact (continuous_id.smul continuous_const).add (mem_Z1_iff.mp c.property).1)⟩
  have : Finite (Z1 G M.V) := Finite.of_injective F fun c d h ↦ by
    apply Subtype.ext
    funext g
    have he := DFunLike.congr_fun (congrArg Subtype.val h) g
    simpa only [F, cocyclePermutation_apply, smul_zero, zero_add] using
      DFunLike.congr_fun he (0 : M.V)
  have : Finite (H1 G M.V) := Finite.of_surjective _
    (QuotientAddGroup.mk'_surjective ((B1 G M.V).addSubgroupOf (Z1 G M.V)))
  exact Finite.of_surjective _ M.explicitH1AddEquivContinuousCohomologyOfDiscrete.surjective

end LowDegrees

section CartierDual

variable {K : Type} [Field K] (Kb : Type) [Field Kb]

variable (K) [Algebra K Kb]

/-- `μ_n(K̄)` is a discrete `Gal(K̄/K)`-module: a root of unity lies in a finite extension of
`K`, whose fixing subgroup is open. -/
instance RootsCoeff.continuousSMul [Algebra.IsAlgebraic K Kb] (n : ℕ) :
    ContinuousSMul Gal(Kb/K) (RootsCoeff Kb n) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
  let E := IntermediateField.adjoin K {((x.toMul : Kbˣ) : Kb)}
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) E.fixingSubgroup_isOpen
  have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
    (IntermediateField.mem_adjoin_simple_self K _)
  exact Additive.toMul.injective (Subtype.ext (Units.ext h))

/-- The `n`-th roots of unity of `K_S`, the fixed field of `ramKernel`, as a discrete
`G_{K,S}`-module: the invariants of `ramKernel` in `μ_n(K̄)`. If every prime factor of `n` lies
in `S`, this is all of `μ_n(K̄)`: `Xⁿ - 1` is separable modulo every prime not dividing `n`, so
the inertia groups outside `S` fix `μ_n`. -/
abbrev rootsOfUnityS (S : Set ℕ) (n : ℕ) : AddSubgroup (RootsCoeff Kb n) :=
  FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)

/-- The Cartier dual `M^D = Hom(M, μ)` of a finite `G_{K,S}`-module `M`, with the action
`(g • f) m = g • f (g⁻¹ • m)`. Every homomorphism `M → μ` takes values in `μ_{#M}`, and these lie
in `K_S` when every prime dividing `#M` lies in `S` (`rootsOfUnityS`). -/
abbrev dualS (S : Set ℕ) (M : Type) [AddCommGroup M] : Type :=
  TauCeti.InternalHom (GalS K Kb S) M (rootsOfUnityS K Kb S (Nat.card M))

end CartierDual

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

open TauCeti TauCeti.ContCohomology

attribute [local instance] TopRep.distribMulAction

/-- **Standard result.** Let `K` be a number field and `S` a finite set of rational primes. If
`M` is a finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`, then
`H^n(G_{K,S}, M)` is finite for every `n`. J. S. Milne, *Arithmetic Duality Theorems*,
2nd ed., BookSurge, 2006, Chapter I, Corollary 4.15 (p. 62), for the set of places of `K` above
`S` and the archimedean places. Degree `0` is `finite_continuousCohomology_zero_of_finite`,
degree `1` is `finite_continuousCohomology_one_galS` (Hermite), degree `2` is
`finite_continuousCohomology_two_galS`, and the higher degrees vanish
(`subsingleton_continuousCohomology_galS_of_three_le`). -/
theorem finite_continuousCohomology_galS (S : Finset ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (hodd : Odd (Nat.card M)) (n : ℕ) :
    Finite (continuousCohomology n M) := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (GalS K Kb S) M.V := ⟨hM.continuous_action⟩
  match n with
  | 0 =>
    have : Finite M := hM.finite
    exact finite_continuousCohomology_zero_of_finite M
  | 1 => exact finite_continuousCohomology_one_galS K Kb S M hM
  | 2 =>
    have := finite_continuousCohomology_two_galS K Kb S M.V hS hodd
    exact Finite.of_surjective _ (ofDiscreteModuleRestrictScalarsIntEquiv M 2).surjective
  | n + 3 =>
    have := subsingleton_continuousCohomology_galS_of_three_le K Kb S M.V hS hodd (n + 3)
      (Nat.le_add_left 3 n)
    have : Subsingleton (continuousCohomology (n + 3) M) :=
      (ofDiscreteModuleRestrictScalarsIntEquiv M (n + 3)).symm.injective.subsingleton
    exact Finite.of_subsingleton

/-- **Standard result.** Let `K` be a number field and `S` a set of rational primes. If `M` is a
finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`, then
`H^n(G_{K,S}, M)` vanishes for `n ≥ 3`. So `cd_p G_{K,S} ≤ 2` for odd `p ∈ S`. J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 4.10 (c) (p. 57):
for `n ≥ 3`, restriction is a bijection from `H^n(G_{K,S}, M)` onto the product of the groups
`H^n(K_v, M)` over the real places `v`. Each of these is the cohomology of a group of order `2`
in positive degree, so it is killed by `2` and by the odd order of `M`. For finite `S` this is
`subsingleton_continuousCohomology_galS_of_three_le`. In general, every class comes from a finite
quotient of `G_{K,S}` (`exists_openNormalSubgroup_eq_zero_of_factor_through`), which factors
through `G_{K,T}` for a finite `T ⊆ S` containing the prime factors of `#M`
(`exists_galS_factor`). -/
theorem subsingleton_continuousCohomology_galS (S : Set ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (hodd : Odd (Nat.card M)) {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (continuousCohomology n M) := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (GalS K Kb S) M.V := ⟨hM.continuous_action⟩
  suffices Subsingleton (continuousCohomology n (ofDiscreteModule ℤ (GalS K Kb S) M.V)) from
    (ofDiscreteModuleRestrictScalarsIntEquiv M n).symm.injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_eq_zero_of_factor_through n x
  have hs : ((Nat.card M).primeFactors : Set ℕ) ⊆ S := by
    intro q hq
    exact hS q (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
  obtain ⟨T, _, hT, φ, ψ, hφ⟩ := exists_galS_factor S _ hs U
  refine hU (GalS K Kb T) φ ψ hφ ?_
  intro A _ _ _ _ _ _ hd
  have hA (q : ℕ) (hq : q.Prime) (hdq : q ∣ Nat.card A) : q ∈ T :=
    hT (Nat.mem_primeFactors.mpr ⟨hq, hdq.trans hd, Nat.card_pos.ne'⟩)
  exact subsingleton_continuousCohomology_galS_of_three_le K Kb T A hA (hodd.of_dvd_nat hd) n hn

end SectionConjecture.Standard
