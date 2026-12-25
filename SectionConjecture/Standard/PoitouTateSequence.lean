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
# The nine-term Poitou–Tate sequence (statement) and the involution groups

Milne, *Arithmetic Duality Theorems*, I, Remark 5.2 (b), derives the product formula (5.2.1)
`χ(G_S, M) · χ(G_S, M^D) = ∏_{v ∈ S} χ(K_v, M)` from the nine-term Poitou–Tate sequence
(Theorem 4.10): its groups are finite, so the alternating product of their orders is one. This
file states that sequence for modules `M` of odd order, the only ones Theorem 5.1 needs, with the
localization maps and the local cup product pairings specified
(`exists_poitouTate_sequence_loc_cup`), and its consequence with all maps only claimed to exist
(`exists_poitouTate_sequence`). For odd `M` the archimedean places contribute nothing. The groups
of an involution `c` of a finite module `M`, `Ĥ⁰(⟨c⟩, M) = M^c / (1 + c)M` (`involutionTateH0`)
and `H¹(⟨c⟩, M) = ker(1 + c) / (1 - c)M` (`involutionH1`), are counted here: they have the same
order (`card_involutionH1_eq`), `#Ĥ⁰ · #(1 + c)M = #M^c`
(`card_involutionTateH0_mul_card_range`), and `Ĥ⁰` is trivial for odd `M`
(`card_involutionTateH0_eq_one_of_odd`).

`Standard/GlobalEulerProduct.lean` derives (5.2.1) from these and the alternating product of
orders along a nine-term exact sequence
(`AddMonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact`).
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
/-- `Hⁿ(K_v, M)` at the place of `K` given by `ι p i` (`locRep` of
`Standard/GlobalEulerProduct.lean`). -/
local notation "HL[" n ", " p ", " i "]" =>
  continuousCohomology n (TopRep.res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)
    (ofDiscreteModule ℤ (GalS K Kb S) M))

set_option hygiene false in
/-- The Pontryagin dual `Hom(X, ℚ/ℤ)` of a finite abelian group `X`, as `Hom(X, μ_{#X}(K̄))`. -/
local notation "Dual(" X ")" => X →+ Additive (rootsOfUnity (Nat.card X) Kb)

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

/-- **Standard result.** The nine-term Poitou–Tate exact sequence for a module of odd order, with
its localization maps and its local pairings, and the finiteness of its groups. Let `K` be a
number field, `S` a finite set of rational primes, `M` a finite discrete `G_{K,S}`-module of odd
order divisible only by primes in `S`, and `M^D = Hom(M, μ)` its Cartier dual. For each prime
`p ∈ S` let the `L_{p,i}` be the completions of `K` at the places over `p` (the map
`ℚ_p ⊗_ℚ K → ∏ᵢ L_{p,i}` bijective), with `ι p i : K̄ → L̄_{p,i}` over `K`. Write
`X^* = Hom(X, ℚ/ℤ)` and `P^j = ∏_v H^j(K_v, M)`, the product over the places `v` above `S`. Then
the groups `H^j(G_{K,S}, M)` and `H^j(G_{K,S}, M^D)` are finite, and there is an exact sequence
`0 → H⁰(G_S, M) → P⁰ → H²(G_S, M^D)^* → H¹(G_S, M) → P¹ → H¹(G_S, M^D)^* → H²(G_S, M) → P² →`
`H⁰(G_S, M^D)^* → 0`
in which
* the maps `H^j(G_S, M) → P^j` are the localizations, at each place restriction along the
  decomposition map `decompHomS (ι p i)` (`locS`);
* the maps `P^j → H^{2-j}(G_S, M^D)^*` send `(x_v)_v` to `z ↦ Σ_v inv_v(x_v ⌣ loc_v z)`, where
  `⌣ : H^j(K_v, M) × H^{2-j}(K_v, M^D) → H²(K_v, μ)` is the cup product of the evaluation pairing
  `M × M^D → μ` (`cartierPairing`).

The archimedean places contribute nothing, as `M` has odd order: a complex place contributes
trivial groups, and at a real place `v` the decomposition group has order two, so
`Ĥ⁰(K_v, M)`, `H¹(K_v, M)` and `H²(K_v, M)` are killed by `2` and by the odd order of `M`. Only
modules of odd order occur in Theorem 5.1: they are `p`-primary for an odd prime `p`. The dual
`X^*` of a finite group `X` is realized as `Hom(X, μ_{#X}(K̄))`, inside `K̄ˣ`.

How the maps are specified. The local invariant `inv_v` is replaced by an injective homomorphism
`j p i : H²(L_{p,i}, μ_{#M}) → K̄ˣ`, the same for the three degrees; `j = θ ∘ inv_v` for an
embedding `θ : (1/#M)ℤ/ℤ → K̄ˣ` is one choice, and any sign conventions for the cup products are
absorbed into `j`. The connecting maps `f₃` and `f₆` are not specified.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I: Theorem 4.10
and the exact sequence stated after it, p. 57, with `P^r_S(K, M)` as defined before Lemma 4.8,
p. 55, the localization maps and the maps `P^r → H^{2-r}(G_S, M^D)^*` dual to the localizations
under local duality (Corollary 2.3); Corollary 4.15, p. 62 (finiteness of `H^r(G_S, M)`);
Remark 5.2 (b), p. 67 (all groups in the sequence are finite). Also J. Neukirch, A. Schmidt and
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, (8.6.10). Needs further
decomposition. Searched Mathlib, TauCeti, openai/math and ClassFieldTheory: no dependency has
Poitou–Tate duality, the localization maps out of `H^j(G_S, M)` beyond `locS`, or the finiteness
of `H²(G_S, M)`; the project's local invariant `inv` (`Standard/LocalInvariant.lean`) is for
nonarchimedean local fields with their topology, not for the `L_{p,i}` here. -/
theorem exists_poitouTate_sequence_loc_cup (S : Finset ℕ)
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
    Finite HG[1, M] ∧ Finite HG[2, M] ∧ Finite HG[1, MD] ∧ Finite HG[2, MD] ∧
      ∃ (f₁ : HG[0, M] →+ ∀ p i, HL[0, p, i])
        (f₂ : (∀ p i, HL[0, p, i]) →+ Dual(HG[2, MD]))
        (f₃ : Dual(HG[2, MD]) →+ HG[1, M])
        (f₄ : HG[1, M] →+ ∀ p i, HL[1, p, i])
        (f₅ : (∀ p i, HL[1, p, i]) →+ Dual(HG[1, MD]))
        (f₆ : Dual(HG[1, MD]) →+ HG[2, M])
        (f₇ : HG[2, M] →+ ∀ p i, HL[2, p, i])
        (f₈ : (∀ p i, HL[2, p, i]) →+ Dual(HG[0, MD])),
        (Function.Injective f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
          Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₆ ∧
          Function.Exact f₆ f₇ ∧ Function.Exact f₇ f₈ ∧ Function.Surjective f₈) ∧
        ∃ j : ∀ p i, HMu[p, i] →+ Additive Kbˣ,
          (∀ p i, Function.Injective (j p i)) ∧
          (∀ x, f₁ x = fun p i ↦ LOC[0, M, p, i] x) ∧
          (∀ y z, (rootsOfUnity _ Kb).subtype.toAdditive (f₂ y z) =
            ∑ p, ∑ i, j p i (PL[p, i].cup 0 2 (y p i) (LOC[2, MD, p, i] z))) ∧
          (∀ x, f₄ x = fun p i ↦ LOC[1, M, p, i] x) ∧
          (∀ y z, (rootsOfUnity _ Kb).subtype.toAdditive (f₅ y z) =
            ∑ p, ∑ i, j p i (PL[p, i].cup 1 1 (y p i) (LOC[1, MD, p, i] z))) ∧
          (∀ x, f₇ x = fun p i ↦ LOC[2, M, p, i] x) ∧
          (∀ y z, (rootsOfUnity _ Kb).subtype.toAdditive (f₈ y z) =
            ∑ p, ∑ i, j p i (PL[p, i].cup 2 0 (y p i) (LOC[0, MD, p, i] z))) := by
  sorry

/-- **Standard result.** The nine-term Poitou–Tate exact sequence for a module of odd order, and
the finiteness of its groups, with its maps only claimed to exist
(`exists_poitouTate_sequence_loc_cup` specifies them). Let `K` be a number field, `S` a finite set
of rational primes, `M` a finite discrete `G_{K,S}`-module of odd order divisible only by primes
in `S`, and `M^D = Hom(M, μ)` its Cartier dual. For each prime `p ∈ S` let the `L_{p,i}` be the
completions of `K` at the places over `p` (the map `ℚ_p ⊗_ℚ K → ∏ᵢ L_{p,i}` bijective), with
`ι p i : K̄ → L̄_{p,i}` over `K`. Write `X^* = Hom(X, ℚ/ℤ)` and `P^j = ∏_v H^j(K_v, M)`, the
product over the places `v` above `S`; the archimedean places contribute nothing, as `M` has odd
order. Then the groups `H^j(G_{K,S}, M)` and `H^j(G_{K,S}, M^D)` are finite, and there is an
exact sequence
`0 → H⁰(G_S, M) → P⁰ → H²(G_S, M^D)^* → H¹(G_S, M) → P¹ → H¹(G_S, M^D)^* → H²(G_S, M) → P² →`
`H⁰(G_S, M^D)^* → 0`.
The dual `X^*` of a finite group `X` is realized as `Hom(X, μ_{#X}(K̄))`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I: the exact
sequence stated after Theorem 4.10, p. 57, with `P^r_S(K, M)` as defined before Lemma 4.8,
p. 55; Corollary 4.15, p. 62 (finiteness of `H^r(G_S, M)`); Remark 5.2 (b), p. 67 (all groups
in the sequence are finite). Also J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of
Number Fields*, 2nd ed., Springer, 2008, (8.6.10). -/
theorem exists_poitouTate_sequence (S : Finset ℕ)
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
    Finite HG[1, M] ∧ Finite HG[2, M] ∧ Finite HG[1, MD] ∧ Finite HG[2, MD] ∧
      ∃ (f₁ : HG[0, M] →+ ∀ p i, HL[0, p, i])
        (f₂ : (∀ p i, HL[0, p, i]) →+ Dual(HG[2, MD]))
        (f₃ : Dual(HG[2, MD]) →+ HG[1, M])
        (f₄ : HG[1, M] →+ ∀ p i, HL[1, p, i])
        (f₅ : (∀ p i, HL[1, p, i]) →+ Dual(HG[1, MD]))
        (f₆ : Dual(HG[1, MD]) →+ HG[2, M])
        (f₇ : HG[2, M] →+ ∀ p i, HL[2, p, i])
        (f₈ : (∀ p i, HL[2, p, i]) →+ Dual(HG[0, MD])),
        Function.Injective f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
          Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₆ ∧
          Function.Exact f₆ f₇ ∧ Function.Exact f₇ f₈ ∧ Function.Surjective f₈ := by
  have H := exists_poitouTate_sequence_loc_cup K Kb S M hS hodd I Lw hL ι
  refine ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, ?_⟩
  exact H.2.2.2.2.imp fun _ ↦ Exists.imp fun _ ↦ Exists.imp fun _ ↦ Exists.imp fun _ ↦
    Exists.imp fun _ ↦ Exists.imp fun _ ↦ Exists.imp fun _ ↦ Exists.imp fun _ h ↦ h.1

end Sequence

end SectionConjecture.Standard
