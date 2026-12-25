import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.LocalGaloisCohomology
import SectionConjecture.PartI.CyclotomicGalS
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import TauCeti.RingTheory.RootsOfUnity.Action
import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.GroupTheory.GroupAction.FixedPoints
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.GroupTheory.Index.Exact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology

/-!
# Three consequences of Poitou–Tate duality for `G_{K,S}`, and the involution groups

Let `K` be a number field, `S` a finite set of rational primes and `M` a finite discrete
`G_{K,S}`-module of odd order divisible only by primes in `S`. This file states the three
consequences of Poitou–Tate duality (Milne, *Arithmetic Duality Theorems*, I, Theorem 4.10) that
the project uses:
* `H²(G_{K,S}, M)` is finite (`finite_continuousCohomology_two_galS`);
* `Hⁿ(G_{K,S}, M) = 0` for `n ≥ 3` (`subsingleton_continuousCohomology_galS_of_three_le`);
* a family of local classes in degree one that is orthogonal, for the sum of the local cup
  product pairings, to the localizations of all global classes of the Cartier dual, is the
  localization of a global class (`exists_poitouTate_exact_one`): one half of the exactness of
  the Poitou–Tate sequence at `P¹`.
Only modules of odd order occur in Theorem 5.1: they are `p`-primary for an odd prime `p`. For
them the archimedean places contribute nothing.

The groups of an involution `c` of a finite module `M`, `Ĥ⁰(⟨c⟩, M) = M^c / (1 + c)M`
(`involutionTateH0`) and `H¹(⟨c⟩, M) = ker(1 + c) / (1 - c)M` (`involutionH1`), are counted
here: they have the same order (`card_involutionH1_eq`), `#Ĥ⁰ · #(1 + c)M = #M^c`
(`card_involutionTateH0_mul_card_range`), and `Ĥ⁰` is trivial for odd `M`
(`card_involutionTateH0_eq_one_of_odd`).
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti TauCeti.ContCohomology

section Involution

variable {G : Type*} [Monoid G] (c : G) (M : Type*) [AddCommGroup M] [DistribMulAction G M]

/-- Tate's `Ĥ⁰(⟨c⟩, M) = M^c / (1 + c)M` for an involution `c`: the fixed points modulo the
norms. At a real place `v` of a number field, with `c` the complex conjugation, this is
`Ĥ⁰(K_v, M)`, and also `H²(K_v, M)` by periodicity of the cohomology of a cyclic group. -/
abbrev involutionTateH0 : Type _ :=
  (AddMonoidHom.id M - DistribSMul.toAddMonoidHom M c).ker ⧸
    (AddMonoidHom.id M + DistribSMul.toAddMonoidHom M c).range.addSubgroupOf
      (AddMonoidHom.id M - DistribSMul.toAddMonoidHom M c).ker

/-- `H¹(⟨c⟩, M) = ker(1 + c) / (1 - c)M` for an involution `c`: a crossed homomorphism on the
group of order two is determined by its value at `c`. At a real place `v` of a number field,
with `c` the complex conjugation, this is `H¹(K_v, M)`. -/
abbrev involutionH1 : Type _ :=
  (AddMonoidHom.id M + DistribSMul.toAddMonoidHom M c).ker ⧸
    (AddMonoidHom.id M - DistribSMul.toAddMonoidHom M c).range.addSubgroupOf
      (AddMonoidHom.id M + DistribSMul.toAddMonoidHom M c).ker

variable {c M}

/-- `#(N.addSubgroupOf H) = #N` for `N ≤ H`. -/
private theorem card_addSubgroupOf_of_le {N H : AddSubgroup M} (h : N ≤ H) :
    Nat.card (N.addSubgroupOf H) = Nat.card N :=
  Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv

/-- `#Ĥ⁰(⟨c⟩, M) · #(1 + c)M = #M^c` for an involution `c`. -/
theorem card_involutionTateH0_mul_card_range (hc : ∀ m : M, c • c • m = m) :
    Nat.card (involutionTateH0 c M) * Nat.card (Set.range fun m : M ↦ m + c • m) =
      Nat.card {m : M // c • m = m} := by
  have hle : (AddMonoidHom.id M + DistribSMul.toAddMonoidHom M c).range ≤
      (AddMonoidHom.id M - DistribSMul.toAddMonoidHom M c).ker := by
    rintro _ ⟨m, rfl⟩
    change m + c • m - c • (m + c • m) = 0
    rw [smul_add, hc, add_comm (c • m), sub_self]
  have hR : Nat.card (Set.range fun m : M ↦ m + c • m) =
      Nat.card (AddMonoidHom.id M + DistribSMul.toAddMonoidHom M c).range := rfl
  have hF : Nat.card {m : M // c • m = m} =
      Nat.card (AddMonoidHom.id M - DistribSMul.toAddMonoidHom M c).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun m ↦ by
      change c • m = m ↔ m - c • m = 0
      rw [sub_eq_zero, eq_comm])
  rw [hR, hF, ← card_addSubgroupOf_of_le hle,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]

/-- **The Herbrand quotient of a finite module is one**, for the group of order two:
`#H¹(⟨c⟩, M) = #Ĥ⁰(⟨c⟩, M)` for an involution `c` of a finite module `M`. -/
theorem card_involutionH1_eq [Finite M] (hc : ∀ m : M, c • c • m = m) :
    Nat.card (involutionH1 c M) = Nat.card (involutionTateH0 c M) := by
  set P := AddMonoidHom.id M + DistribSMul.toAddMonoidHom M c
  set Q := AddMonoidHom.id M - DistribSMul.toAddMonoidHom M c
  have hP : P.range ≤ Q.ker := by
    rintro _ ⟨m, rfl⟩
    change m + c • m - c • (m + c • m) = 0
    rw [smul_add, hc, add_comm (c • m), sub_self]
  have hQ : Q.range ≤ P.ker := by
    rintro _ ⟨m, rfl⟩
    change m - c • m + c • (m - c • m) = 0
    rw [smul_sub, hc, sub_add_sub_cancel, sub_self]
  have h0 : Nat.card (involutionTateH0 c M) * Nat.card P.range = Nat.card Q.ker := by
    rw [← card_addSubgroupOf_of_le hP, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]
  have h1 : Nat.card (involutionH1 c M) * Nat.card Q.range = Nat.card P.ker := by
    rw [← card_addSubgroupOf_of_le hQ, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]
  have hPM : Nat.card P.ker * Nat.card P.range = Nat.card M := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  have hQM : Nat.card Q.ker * Nat.card Q.range = Nat.card M := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  have hpos : 0 < Nat.card P.range * Nat.card Q.range := Nat.mul_pos Nat.card_pos Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc _ = Nat.card (involutionH1 c M) * Nat.card Q.range * Nat.card P.range := by ring
    _ = Nat.card (involutionTateH0 c M) * Nat.card P.range * Nat.card Q.range := by
      rw [h1, h0, hPM, ← hQM]
    _ = _ := by ring

/-- `Ĥ⁰(⟨c⟩, M)` is trivial for an involution `c` of a module `M` of odd order: a fixed point
`m` is the norm `(1 + c)(k • m)` for `2k ≡ 1` modulo `#M`. -/
theorem card_involutionTateH0_eq_one_of_odd [Finite M] (hc : ∀ m : M, c • c • m = m)
    (hodd : Odd (Nat.card M)) : Nat.card (involutionTateH0 c M) = 1 := by
  obtain ⟨k, hk⟩ := hodd
  have hR : Nat.card (Set.range fun m : M ↦ m + c • m) = Nat.card {m : M // c • m = m} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun m ↦ ⟨?_, fun hm ↦ ?_⟩)
    · rintro ⟨n, rfl⟩
      rw [smul_add, hc, add_comm]
    · refine ⟨(k + 1) • m, ?_⟩
      have h2 : (2 * k + 1) • m = 0 := by
        rw [← hk]
        exact card_nsmul_eq_zero'
      change (k + 1) • m + c • (k + 1) • m = m
      rw [smul_comm c (k + 1) m, hm, ← two_nsmul, smul_smul, mul_add, mul_one,
        show 2 * k + 2 = (2 * k + 1) + 1 by ring, add_nsmul, h2, zero_add, one_nsmul]
  have h := card_involutionTateH0_mul_card_range hc
  rw [hR] at h
  have : Nonempty {m : M // c • m = m} := ⟨⟨0, smul_zero c⟩⟩
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.trans (one_mul _).symm)

end Involution

section RootsCoeff

variable (Kb : Type) [Field Kb]

/-- The `n`-th roots of unity of `K̄`, written additively, with the discrete topology. -/
abbrev RootsCoeff (n : ℕ) : Type := Additive (rootsOfUnity n Kb)

instance RootsCoeff.instTopologicalSpace (n : ℕ) : TopologicalSpace (RootsCoeff Kb n) := ⊥

instance RootsCoeff.instDiscreteTopology (n : ℕ) : DiscreteTopology (RootsCoeff Kb n) := ⟨rfl⟩

variable (K : Type) [Field K] [Algebra K Kb]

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

end RootsCoeff

section Sequence

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter' {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

set_option hygiene false in
/-- `Hⁿ(G_{K,S}, X)`. -/
local notation "HG[" n ", " X "]" =>
  continuousCohomology n (ofDiscreteModule ℤ (GalS K Kb S) X)

set_option hygiene false in
/-- The Cartier dual `Hom(M, μ_{#M}(K_S))` of `M` (`dualS` of
`Standard/GlobalGaloisCohomology.lean`). -/
local notation "MD" =>
  InternalHom (GalS K Kb S) M
    (FixedPoints.addSubgroup (ramKernel K Kb S) (Additive (rootsOfUnity (Nat.card M) Kb)))

set_option hygiene false in
/-- `Hⁿ(K_v, M)` at the place of `K` given by `ι p i`. -/
local notation "HL[" n ", " p ", " i "]" =>
  continuousCohomology n (TopRep.res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)
    (ofDiscreteModule ℤ (GalS K Kb S) M))

/-- **The evaluation pairing** `M × M^D → μ_{#M}(K_S)`, `(m, φ) ↦ φ(m)`, of a discrete
`G_{K,S}`-module `M` and its Cartier dual: the coefficient pairing of the cup products in
Poitou–Tate duality. -/
noncomputable def cartierPairing (S : Set ℕ) (M : Type) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (GalS K Kb S) M] :
    TopPairing (ofDiscreteModule ℤ (GalS K Kb S) M)
      (ofDiscreteModule ℤ (GalS K Kb S) (InternalHom (GalS K Kb S) M
        (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb (Nat.card M)))))
      (ofDiscreteModule ℤ (GalS K Kb S)
        (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb (Nat.card M)))) :=
  ofDiscreteModulePairing (InternalHom.evalPairing (GalS K Kb S)).flip
    InternalHom.evalPairing_flip_equivariant

set_option hygiene false in
/-- The localization `Hⁿ(G_{K,S}, X) → Hⁿ(K_v, X)` at the place given by `ι p i` (`locS`). -/
local notation "LOC[" n ", " X ", " p ", " i "]" =>
  (locS (ι p i) (S : Set ℕ) (ofDiscreteModule ℤ (GalS K Kb S) X) n).hom

set_option hygiene false in
/-- The evaluation pairing `M × M^D → μ_{#M}` over the completion given by `ι p i`. -/
local notation "PL[" p ", " i "]" =>
  (cartierPairing K Kb (S : Set ℕ) M).res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)

set_option hygiene false in
/-- `H²(K_v, μ_{#M})` at the place given by `ι p i`. -/
local notation "HMu[" p ", " i "]" =>
  continuousCohomology 2 (TopRep.res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)
    (ofDiscreteModule ℤ (GalS K Kb S)
      (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb (Nat.card M)))))

/-! ### Three consequences of Poitou–Tate duality

The three statements below are what the project uses of Poitou–Tate duality for `G_{K,S}`. They
are proved in Milne's order (*Arithmetic Duality Theorems*, I, proof of Theorem 4.10,
pp. 58–62), from the sequence of `Ext_{G_S}(M^D, -)` groups of
`0 → E_S → J_S → C_S → 0`, the `S`-units, `S`-idèles and `S`-idèle classes of `K_S`:
* **A**, Tate–Nakayama for a class formation (Milne I, Theorems 1.8 and 1.13):
  `Ext^r(M^D, C_S) ≅ H^{2-r}(G_S, M^D)^*` for `r = 1, 2`, and `Ext^r(M^D, C_S) = 0` for `r ≥ 3`;
* **B**, the class formation `(G_S, C_S)` (Milne I, 4.2–4.6), with its global invariant the sum
  of the local invariants;
* **C**, the idèle terms (Milne I, 4.12–4.13): `Ext^r(M^D, E_S) = H^r(G_S, M)` and
  `Ext^r(M^D, J_S) = P^r = ∏_v H^r(K_v, M)` for `r ≥ 1`, compatibly with localization;
* **D(0,2)**, local duality `H²(K_v, M) ≅ H⁰(K_v, M^D)^*`.
The letters are those of the plan on issue #1768, where the pieces are stated and claimed. The
three statements are not to be proved directly: each docstring names the pieces it follows from.
-/

/-- **Standard result.** Let `K` be a number field, `S` a finite set of rational primes and `M` a
finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`. Then
`H²(G_{K,S}, M)` is finite. (For `H⁰` and `H¹` this is proved:
`finite_continuousCohomology_zero_of_finite` and `finite_continuousCohomology_one_galS` in
`Standard/GlobalGaloisCohomology.lean`.)

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I,
Corollary 4.15, p. 62. That corollary needs only that `#M` is a unit away from `S`; the order of
`M` is assumed odd because the planned proof, below, uses the places above `S` only.

Planned proof (from pieces A, B, C and D(0,2) above): the `Ext_{G_S}(M^D, -)` sequence contains
`Ext¹(M^D, C_S) → Ext²(M^D, E_S) → Ext²(M^D, J_S)`, that is, `H¹(G_S, M^D)^* → H²(G_S, M) → P²`.
The first group is finite as `H¹(G_S, M^D)` is (Hermite), and `P²` is finite by local duality.
Searched Mathlib, TauCeti, openai/math and ClassFieldTheory: no dependency has Poitou–Tate
duality for `G_S` or the finiteness of `H²(G_S, M)`. -/
theorem finite_continuousCohomology_two_galS (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M)) :
    Finite HG[2, M] := by
  sorry

/-- **Standard result.** Let `K` be a number field, `S` a finite set of rational primes and `M` a
finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`. Then
`Hⁿ(G_{K,S}, M) = 0` for `n ≥ 3`: `cd_p G_{K,S} ≤ 2` for the odd primes `p ∈ S`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I,
Theorem 4.10 (c), p. 57: for `n ≥ 3`, restriction maps `Hⁿ(G_S, M)` bijectively onto the product
of the `Hⁿ(K_v, M)` over the real places `v`. Each of these is the cohomology of a group of
order two in positive degree, so it is killed by `2` and by the odd order of `M`.

Planned proof (from pieces A, B, C and D(0,2) above): in the `Ext_{G_S}(M^D, -)` sequence,
`Ext³(M^D, E_S) = H³(G_S, M)` lies between `Ext²(M^D, J_S) → Ext²(M^D, C_S)`, that is,
`P² → H⁰(G_S, M^D)^*`, and `Ext³(M^D, J_S) = P³ = 0`. That map is onto, by local duality and
the injectivity of `H⁰(G_S, M^D) → ∏_v H⁰(K_v, M^D)`. For `n ≥ 4`, `Hⁿ(G_S, M)` lies between
`Ext^{n-1}(M^D, C_S) = 0` and `P^n = 0`. Searched as for
`finite_continuousCohomology_two_galS`; TauCeti's cohomological dimension results are for
pro-`p` groups, not for `G_S`. -/
theorem subsingleton_continuousCohomology_galS_of_three_le (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M)) (n : ℕ)
    (hn : 3 ≤ n) :
    Subsingleton HG[n, M] := by
  sorry

/-- **Standard result.** Exactness of the Poitou–Tate sequence at `P¹`, in one direction, for a
module of odd order. Let `K` be a number field, `S` a finite set of rational primes, `M` a finite
discrete `G_{K,S}`-module of odd order divisible only by primes in `S`, and `M^D = Hom(M, μ)` its
Cartier dual. For each prime `p ∈ S` let the `L_{p,i}` be the completions of `K` at the places
over `p` (the map `ℚ_p ⊗_ℚ K → ∏ᵢ L_{p,i}` bijective), with `ι p i : K̄ → L̄_{p,i}` over `K`.
Let `y = (y_v)_v` be a family of classes `y_v ∈ H¹(K_v, M)`, over the places `v` above `S`. If
`Σ_v inv_v(y_v ⌣ loc_v z) = 0` for every `z ∈ H¹(G_{K,S}, M^D)`, then `y` is the localization
of a class of `H¹(G_{K,S}, M)`. Here `loc_v` is restriction along the decomposition map
`decompHomS (ι p i)` (`locS`), and `⌣ : H¹(K_v, M) × H¹(K_v, M^D) → H²(K_v, μ)` is the cup
product of the evaluation pairing `M × M^D → μ` (`cartierPairing`). In the Poitou–Tate sequence
`H¹(G_S, M) → P¹ → H¹(G_S, M^D)^*` this is the inclusion of the kernel of the second map in the
image of the first; the other inclusion is global reciprocity, and is not stated. The archimedean
places contribute nothing, as `M` has odd order.

How `inv_v` is specified. It is replaced by an injective homomorphism
`j p i : H²(L_{p,i}, μ_{#M}) → K̄ˣ`; `j = θ ∘ inv_v` for one embedding `θ : (1/#M)ℤ/ℤ → K̄ˣ` is a
choice, and sign conventions for the cup product are absorbed into `j`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I: Theorem 4.10
and the exact sequence stated after it, p. 57, with `P^r_S(K, M)` as defined before Lemma 4.8,
p. 55, and the map `P¹ → H¹(G_S, M^D)^*` dual to the localization under local duality
(Corollary 2.3). Also J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., Springer, 2008, (8.6.10).

Planned proof (from pieces A, B and C above): the `Ext_{G_S}(M^D, -)` sequence contains
`Ext¹(M^D, E_S) → Ext¹(M^D, J_S) → Ext¹(M^D, C_S)`, that is, `H¹(G_S, M) → P¹ → H¹(G_S, M^D)^*`.
The first map is the localization by C. The second is the cup product formula by A and the sum
formula for the invariants in B. Searched Mathlib, TauCeti, openai/math and ClassFieldTheory: no
dependency has Poitou–Tate duality; the project's local invariant `inv`
(`Standard/LocalInvariant.lean`) is for nonarchimedean local fields with their topology, not for
the `L_{p,i}` here. -/
theorem exists_poitouTate_exact_one (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M))
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) :
    ∃ j : ∀ p i, HMu[p, i] →+ Additive Kbˣ, (∀ p i, Function.Injective (j p i)) ∧
      ∀ y : ∀ p i, HL[1, p, i],
        (∀ z : HG[1, MD], ∑ p, ∑ i, j p i (PL[p, i].cup 1 1 (y p i) (LOC[1, MD, p, i] z)) = 0) →
        ∃ x : HG[1, M], ∀ p i, LOC[1, M, p, i] x = y p i := by
  sorry

end Sequence

end SectionConjecture.Standard
