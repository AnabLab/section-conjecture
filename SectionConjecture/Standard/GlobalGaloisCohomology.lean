import SectionConjecture.Standard.PrimeEulerInduction
import SectionConjecture.Standard.ArchimedeanConjugation
import SectionConjecture.Standard.EulerDimension
import SectionConjecture.Standard.FiniteRamification
import SectionConjecture.Standard.FiniteQuotientDescent
import SectionConjecture.Standard.GlobalEulerProduct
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

Finiteness, cohomological dimension and the Euler characteristic formula for the Galois group
`G_{K,S}` of the maximal extension of
a number field `K` unramified outside the places above a set `S` of rational primes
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
`p`-primary for an odd prime `p`. Their prime support is `S \ {2}`.

The argument below uses the Euler formula as the one global cohomological input.
First, Hermite–Minkowski bounds the affine actions encoding continuous 1-cocycles.
In particular, the left side of the Euler formula is positive, which implies finiteness
in degree two. For a finite set of primes, `EulerData` then supplies dimension shifting
with finite coinduced modules. For an arbitrary set, every cohomology class comes from
a finite quotient, and that quotient factors through a group with finite ramification set.

A proof of the Euler formula itself can use the independent results for degrees zero
and one below. Any required degree-two finiteness argument must be independent of
`finite_continuousCohomology_galS`, which is a consequence of that formula.

The prime-exponent case is the remaining Euler input. Finite coinduction and the Euler
identity for these coefficients show that restriction to the real places is injective
in degree three and surjective in degree two. Counting the images of the connecting maps
then gives the full identity by induction on the order of the module. In particular,
multiplicativity follows for arbitrary short exact sequences. The prime-exponent proof
must be independent of this multiplicativity statement.

Local Tate duality and global reciprocity for cup products, the rest of item B9, need cup
products and localization maps for continuous cohomology (item A10). They are not stated here.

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

private theorem isFiniteDiscreteRep_ofDiscreteModule {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A] :
    IsFiniteDiscreteRep (ofDiscreteModule ℤ G A) :=
  ⟨inferInstanceAs (Finite A), inferInstanceAs (DiscreteTopology A),
    (continuous_smul : Continuous (fun x : G × A ↦ x.1 • x.2))⟩

/-- The Euler quotient `#H⁰(G, M) · #H²(G, M) · (#M)^d / (#H¹(G, M) · ∏_v #M^{c v})` of a
discrete `G`-module `M`. For `G = G_{K,S}`, `d = [K : ℚ]` and `c v` generating the decomposition
groups at the infinite places, this is the quotient `φ(M)` of J. S. Milne, *Arithmetic Duality
Theorems*, 2nd ed., Chapter I, §5, p. 68, of `χ(G_S, M)` by `∏_{v arch} #H⁰(G_v, M) / |#M|_v`. -/
noncomputable def eulerQuotient {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ι : Type} [Fintype ι] (c : ι → G) (d : ℕ) (M : Type) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] : ℚ :=
  (Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G M)) *
      Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G M)) * Nat.card M ^ d : ℕ) /
    (Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ G M)) *
      ∏ v, Nat.card {m : M // c v • m = m} : ℕ)

omit [NumberField K] [IsAlgClosure K Kb] [CharZero Kb] in
/-- The primes dividing an odd number all lie in `S \ {2}` if they lie in `S`. -/
private theorem mem_sdiff_two {S : Set ℕ} {n : ℕ} (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S)
    (hodd : Odd n) (q : ℕ) (hq : q.Prime) (hd : q ∣ n) : q ∈ S \ {2} :=
  ⟨hS q hq hd, fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd)
    (even_iff_two_dvd.mpr ((Set.mem_singleton_iff.mp h2) ▸ hd))⟩

omit [NumberField K] [IsAlgClosure K Kb] [CharZero Kb] in
/-- A number whose prime factors lie in `S \ {2}` is odd. -/
private theorem odd_of_mem_sdiff_two {S : Set ℕ} {n : ℕ}
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S \ {2}) : Odd n :=
  Nat.not_even_iff_odd.mp fun he ↦
    (hs 2 Nat.prime_two (even_iff_two_dvd.mp he)).2 (Set.mem_singleton 2)

private theorem eulerQuotient_galS_eq_one_iff (S : Finset ℕ)
    (c : NumberField.InfinitePlace K → GalS K Kb S)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M] :
    eulerQuotient c (Module.finrank ℚ K) M = 1 ↔
      Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ (GalS K Kb S) M)) *
          ∏ v, Nat.card {m : M // c v • m = m} =
        Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ (GalS K Kb S) M)) *
          Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ (GalS K Kb S) M)) *
            Nat.card M ^ Module.finrank ℚ K := by
  have := finite_continuousCohomology_one_galS K Kb S _ (isFiniteDiscreteRep_ofDiscreteModule M)
  have hden : Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ (GalS K Kb S) M)) *
      ∏ v, Nat.card {m : M // c v • m = m} ≠ 0 := by
    refine Nat.mul_ne_zero Nat.card_pos.ne' (Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_)
    have : Nonempty {m : M // c v • m = m} := ⟨⟨0, smul_zero _⟩⟩
    exact Nat.card_pos.ne'
  rw [eulerQuotient, div_eq_one_iff_eq (by exact_mod_cast hden), Nat.cast_inj, eq_comm]

/-- **Standard result.** The Euler quotients of a module and of its Cartier dual multiply to
one. Let `K` be a number field, `S` a finite set of rational primes, `M` a finite discrete
`G_{K,S}`-module of odd order divisible only by primes in `S`, and `M^D = Hom(M, μ)` its Cartier
dual (`dualS`). Let `c v` be as in `card_continuousCohomology_one_galS`. Then
`φ(M) · φ(M^D) = 1` for `φ = eulerQuotient`. J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed.,
BookSurge, 2006, Chapter I, p. 68, after Remark 5.2: Poitou–Tate (Theorem 4.10) for finite `S`
gives `χ(G_S, M) · χ(G_S, M^D) = ∏_{v ∈ S} χ(K_v, M)` ((5.2.1)), and Remark 5.2 (b) evaluates the
right side by the local Euler characteristic (Theorem 2.8), the product formula and archimedean
duality (Theorem 2.13). Searched Mathlib, TauCeti, openai/math and ClassFieldTheory: no
dependency has Poitou–Tate duality or the global Euler characteristic. -/
theorem eulerQuotient_galS_mul_eulerQuotient_dualS (S : Finset ℕ)
    (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M)) :
    eulerQuotient (fun v ↦ (c v : GalS K Kb S)) (Module.finrank ℚ K) M *
        eulerQuotient (fun v ↦ (c v : GalS K Kb S)) (Module.finrank ℚ K) (dualS K Kb S M) =
      1 := by
  have hden (X : Type) [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
      [DistribMulAction (GalS K Kb S) X] [ContinuousSMul (GalS K Kb S) X] [Finite X] :
      Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ (GalS K Kb S) X)) *
        ∏ v, Nat.card {m : X // (c v : GalS K Kb S) • m = m} ≠ 0 := by
    have := finite_continuousCohomology_one_galS K Kb S _ (isFiniteDiscreteRep_ofDiscreteModule X)
    refine Nat.mul_ne_zero Nat.card_pos.ne' (Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_)
    have : Nonempty {m : X // (c v : GalS K Kb S) • m = m} := ⟨⟨0, smul_zero _⟩⟩
    exact Nat.card_pos.ne'
  rw [eulerQuotient, eulerQuotient, div_mul_div_comm, div_eq_one_iff_eq (by
    rw [← Nat.cast_mul]
    exact_mod_cast Nat.mul_ne_zero (hden M) (hden (dualS K Kb S M)))]
  exact_mod_cast card_euler_mul_card_euler_dual K Kb S c hc M hS hodd

/-- **Standard result.** For a module killed by an odd prime, the Euler quotient is invariant
under Cartier duality. Let `K`, `S`, `c` and `M` be as in
`eulerQuotient_galS_mul_eulerQuotient_dualS` (so `M` has odd order), and let `p • M = 0` for a
prime `p`. Then `φ(M^D) = φ(M)` for `φ = eulerQuotient` and the Cartier dual `M^D` (`dualS`).
Only modules of odd order occur in Theorem 5.1. J. S. Milne, *Arithmetic Duality Theorems*,
2nd ed., BookSurge, 2006, Chapter I, proof of Theorem 5.1 (pp. 69–70): take a finite Galois
extension `L ⊆ K_S` of `K` splitting `M` and containing `μ_p`, reduce as in the proof of Theorem 2.8
(using 2.10) to `Gal(L/K)` cyclic of order prime to `p`, compare the classes of the cohomology of
`M` and `M^D` over `G_{L,S}` in `R_{𝔽_p}(Gal(L/K))` by Lemma 5.4, and compare the factors at the
real places directly. Needs further decomposition. Searched Mathlib, TauCeti, openai/math and
ClassFieldTheory: no dependency has the global Euler characteristic. -/
theorem eulerQuotient_dualS_galS_eq (S : Finset ℕ)
    (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M)) {p : ℕ}
    (hp : p.Prime) (hpM : ∀ m : M, p • m = 0) :
    eulerQuotient (fun v ↦ (c v : GalS K Kb S)) (Module.finrank ℚ K) (dualS K Kb S M) =
      eulerQuotient (fun v ↦ (c v : GalS K Kb S)) (Module.finrank ℚ K) M := by
  sorry

/-- **Standard result.** Tate's global Euler characteristic formula for a module killed by an
odd prime: the case of `card_continuousCohomology_one_galS` in which `p • M = 0` for a prime `p`.
J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, proof of
Theorem 5.1 (pp. 69–70), including Lemma 5.4 and the reduction to a cyclic
extension of order prime to `p` containing `μ_p`. Here the proof of multiplicativity uses
this prime-exponent case, so this goal must be proved independently of multiplicativity. -/
theorem card_continuousCohomology_one_galS_of_nsmul_eq_zero (S : Finset ℕ)
    (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M)) {p : ℕ}
    (hp : p.Prime) (hpM : ∀ m : M, p • m = 0) :
    Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ (GalS K Kb S) M)) *
        ∏ v, Nat.card {m : M // (c v : GalS K Kb S) • m = m} =
      Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ (GalS K Kb S) M)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ (GalS K Kb S) M)) *
          Nat.card M ^ Module.finrank ℚ K := by
  have h := eulerQuotient_galS_mul_eulerQuotient_dualS K Kb S c hc M hS hodd
  rw [eulerQuotient_dualS_galS_eq K Kb S c hc M hS hodd hp hpM] at h
  refine (eulerQuotient_galS_eq_one_iff K Kb S _ M).mp ?_
  have h0 : 0 ≤ eulerQuotient (fun v ↦ (c v : GalS K Kb S)) (Module.finrank ℚ K) M :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases mul_self_eq_one_iff.mp h with h | h
  · exact h
  · linarith

omit [CharZero Kb] in
private theorem totallyDisconnectedSpace_galS (S : Set ℕ) :
    TotallyDisconnectedSpace (GalS K Kb S) := by
  have : TotallyDisconnectedSpace Gal(Kb/K) :=
    inferInstanceAs (TotallyDisconnectedSpace (InfiniteGalois.profiniteGalGrp K Kb))
  have : IsClosed (ramKernel K Kb S : Set Gal(Kb/K)) := Subgroup.isClosed_topologicalClosure _
  infer_instance

/-- Dévissage along `0 → M[p] → M → M ⧸ M[p] → 0` for a prime `p` dividing `#M`, among the
modules of odd order: the prime support is `S \ {2}`. -/
private theorem eulerQuotient_galS_eq_one (S : Finset ℕ)
    (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1)) (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M],
      Nat.card M = n → (∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) → Odd (Nat.card M) →
      eulerQuotient (fun v ↦ (c v : GalS K Kb S)) (Module.finrank ℚ K) M = 1 := by
  intro M _ _ _ _ _ _ _ hS hodd
  have : TotallyDisconnectedSpace (GalS K Kb S) := totallyDisconnectedSpace_galS K Kb S
  let D : PrimeEulerData ((S : Set ℕ) \ {2}) (fun v ↦ (c v : GalS K Kb S))
      (Module.finrank ℚ K) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      exact (map_pow (galSMk (K := K) (Kb := Kb) S) (c v) 2).symm.trans
        (by rw [archimedean_conjugation_sq c hc, map_one])
    · intro T _ _ _ _ _ _
      exact finite_continuousCohomology_one_galS K Kb S _ (isFiniteDiscreteRep_ofDiscreteModule T)
    · intro T _ _ _ _ _ _ hs p hp ht
      exact card_continuousCohomology_one_galS_of_nsmul_eq_zero K Kb S c hc T
        (fun q hq hd ↦ (hs q hq hd).1) (odd_of_mem_sdiff_two hs) hp ht
  exact (eulerQuotient_galS_eq_one_iff K Kb S _ M).mpr
    (D.toEulerData.euler M (mem_sdiff_two hS hodd))

/-- **Standard result.** The Euler quotient is multiplicative. Let `K` be a number field, `S` a
finite set of rational primes and `0 → A → B → C → 0` a short exact sequence of finite discrete
`G_{K,S}`-modules of odd order divisible only by primes in `S`. Let `c v` be as in
`card_continuousCohomology_one_galS`. Then `φ(B) = φ(A) · φ(C)` for `φ = eulerQuotient`.
All cohomology groups here are finite (Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I,
Corollary 4.15, p. 62), so the natural cardinals are their orders. J. S. Milne, *Arithmetic
Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Lemma 5.3 (p. 69). Milne truncates
the long exact sequence in degree five, uses Theorem 4.10 (c) to replace degrees at least three
by the real places, and uses periodicity for groups of order two. Here we derive the result
from the prime-exponent case of the Euler formula by comparing the degree-two boundaries. -/
theorem eulerQuotient_galS_eq_mul (S : Finset ℕ) (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1))
    {A B C : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (GalS K Kb S) A] [ContinuousSMul (GalS K Kb S) A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction (GalS K Kb S) B] [ContinuousSMul (GalS K Kb S) B] [Finite B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction (GalS K Kb S) C] [ContinuousSMul (GalS K Kb S) C]
    (E : DiscreteShortExact (GalS K Kb S) A B C)
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card B → q ∈ S) (hodd : Odd (Nat.card B)) :
    eulerQuotient (fun v ↦ (c v : GalS K Kb S)) (Module.finrank ℚ K) B =
      eulerQuotient (fun v ↦ (c v : GalS K Kb S)) (Module.finrank ℚ K) A *
        eulerQuotient (fun v ↦ (c v : GalS K Kb S)) (Module.finrank ℚ K) C := by
  have := Finite.of_injective _ E.incl_injective
  have := Finite.of_surjective _ E.proj_surjective
  have hA (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card A) : q ∈ S :=
    hS q hq (hd.trans (by rw [card_of_discreteShortExact E]; exact dvd_mul_right _ _))
  have hC (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card C) : q ∈ S :=
    hS q hq (hd.trans (by rw [card_of_discreteShortExact E]; exact dvd_mul_left _ _))
  have hAB : Nat.card A ∣ Nat.card B := by
    rw [card_of_discreteShortExact E]; exact dvd_mul_right _ _
  have hCB : Nat.card C ∣ Nat.card B := by
    rw [card_of_discreteShortExact E]; exact dvd_mul_left _ _
  rw [eulerQuotient_galS_eq_one K Kb S c hc _ B rfl hS hodd,
    eulerQuotient_galS_eq_one K Kb S c hc _ A rfl hA (hodd.of_dvd_nat hAB),
    eulerQuotient_galS_eq_one K Kb S c hc _ C rfl hC (hodd.of_dvd_nat hCB), one_mul]

/-- **Standard result.** Tate's global Euler characteristic formula, for modules of odd order.
Let `K` be a number field, `S` a finite set of rational primes and `M` a finite discrete
`G_{K,S}`-module of odd order divisible only by primes in `S`. For each infinite place `v` let
`c v` generate the decomposition group: complex conjugation for an embedding `Kb → ℂ` extending
`v` if `v` is real, and `1` if `v` is complex. Then
`#H¹(G_{K,S}, M) · ∏_{v | ∞} #M^{c v} = #H⁰(G_{K,S}, M) · #H²(G_{K,S}, M) · (#M)^{[K:ℚ]}`.
J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 5.1
(p. 67): `#H⁰ · #H² / #H¹ = ∏_{v arch} #H⁰(G_v, M) / |#M|_v`, where the normalized absolute
values give `∏_{v arch} |#M|_v = (#M)^{[K:ℚ]}`. -/
theorem card_continuousCohomology_one_galS (S : Finset ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (hodd : Odd (Nat.card M)) (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1)) :
    Nat.card (continuousCohomology 1 M) *
        ∏ v, Nat.card {m : M // M.ρ (c v : GalS K Kb S) m = m} =
      Nat.card (continuousCohomology 0 M) * Nat.card (continuousCohomology 2 M) *
        Nat.card M ^ Module.finrank ℚ K := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (GalS K Kb S) M.V := ⟨hM.continuous_action⟩
  have h := (eulerQuotient_galS_eq_one_iff K Kb S _ M.V).mp
    (eulerQuotient_galS_eq_one K Kb S c hc _ M.V rfl hS hodd)
  simp only [← fun n ↦ Nat.card_congr (ofDiscreteModuleRestrictScalarsIntEquiv M n).toEquiv]
  exact h

/-- The inputs of dimension shifting for `G_{K,S}` and the modules of odd order. -/
private theorem exists_eulerData_galS (S : Finset ℕ) :
    ∃ c : NumberField.InfinitePlace K → GalS K Kb S,
      EulerData ((S : Set ℕ) \ {2}) c (Module.finrank ℚ K) := by
  obtain ⟨c, hc⟩ := exists_archimedean_conjugations K Kb
  refine ⟨fun v ↦ (c v : GalS K Kb S), ?_, ?_, ?_⟩
  · intro v
    exact (map_pow (galSMk (K := K) (Kb := Kb) S) (c v) 2).symm.trans
      (by rw [archimedean_conjugation_sq c hc, map_one])
  · intro M _ _ _ _ _ _
    exact finite_continuousCohomology_one_galS K Kb S _ (isFiniteDiscreteRep_ofDiscreteModule M)
  · intro M _ _ _ _ _ _ hs
    exact card_continuousCohomology_one_galS K Kb S _ (isFiniteDiscreteRep_ofDiscreteModule M)
      (fun q hq hd ↦ (hs q hq hd).1) (odd_of_mem_sdiff_two hs) c hc

/-- **Standard result.** Let `K` be a number field and `S` a finite set of rational primes. If
`M` is a finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`, then
`H^n(G_{K,S}, M)` is finite for every `n`. J. S. Milne, *Arithmetic Duality Theorems*,
2nd ed., BookSurge, 2006, Chapter I, Corollary 4.15 (p. 62), for the set of places of `K` above
`S` and the archimedean places. -/
theorem finite_continuousCohomology_galS (S : Finset ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (hodd : Odd (Nat.card M)) (n : ℕ) :
    Finite (continuousCohomology n M) := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (GalS K Kb S) M.V := ⟨hM.continuous_action⟩
  have := totallyDisconnectedSpace_galS K Kb S
  obtain ⟨c, D⟩ := exists_eulerData_galS K Kb S
  let : Finite (continuousCohomology n (ofDiscreteModule ℤ (GalS K Kb S) M.V)) :=
    D.finite (M := M.V) (mem_sdiff_two hS hodd) n
  exact Finite.of_surjective _ (ofDiscreteModuleRestrictScalarsIntEquiv M n).surjective

/-- **Standard result.** Let `K` be a number field and `S` a set of rational primes. If `M` is a
finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`, then
`H^n(G_{K,S}, M)` vanishes for `n ≥ 3`. So `cd_p G_{K,S} ≤ 2` for odd `p ∈ S`. J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 4.10 (c) (p. 57):
for `n ≥ 3`, restriction is a bijection from `H^n(G_{K,S}, M)` onto the product of the groups
`H^n(K_v, M)` over the real places `v`. Each of these is the cohomology of a group of order `2`
in positive degree, so it is killed by `2` and by the odd order of `M`. -/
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
  have := totallyDisconnectedSpace_galS K Kb T
  obtain ⟨c, D⟩ := exists_eulerData_galS K Kb T
  have hA (q : ℕ) (hq : q.Prime) (hdq : q ∣ Nat.card A) : q ∈ T :=
    hT (Nat.mem_primeFactors.mpr ⟨hq, hdq.trans hd, Nat.card_pos.ne'⟩)
  exact D.subsingleton_of_tateVanishing (mem_sdiff_two hA (hodd.of_dvd_nat hd))
    (tateVanishing_of_odd _ (hodd.of_dvd_nat hd)) n hn

end SectionConjecture.Standard
