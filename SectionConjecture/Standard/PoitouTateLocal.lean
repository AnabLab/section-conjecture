import SectionConjecture.Standard.FiniteLocalDualityTwo
import SectionConjecture.Standard.PoitouTateSequence

/-!
# Local Tate duality in degrees two and zero, at a place of `K` above `S`

Let `K` be a number field, `S` a finite set of rational primes, `M` a finite discrete
`G_{K,S}`-module whose order has its prime factors in `S`, and `M^D = Hom(M, μ_{#M}(K_S))` its
Cartier dual. At a finite extension `L` of `ℚ_p`, with `ι : K̄ → L̄` over `K`, the modules `M`,
`M^D` and `μ_{#M}` are `G_L`-modules through the decomposition map `decompHomS ι`. This file states
local Tate duality in degrees `(2, 0)` for them
(`bijective_cup_two_zero_and_card_h2_rootsOfUnity`): the cup product
`H²(L, M) → Hom(H⁰(L, M^D), H²(L, μ_{#M}))` is bijective, and `H²(L, μ_{#M})` is cyclic of order
`#M`.

This is piece D(0,2) of the plan on issue #1768 for Poitou–Tate duality: it gives the surjectivity
of `P² → H⁰(G_S, M^D)^*`, which kills `H³(G_S, M)`, and the finiteness of `P²`.
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti TauCeti.ContCohomology

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

-- The statement keeps the section's `[NumberField K]`, although the proof does not use it.
set_option linter.unusedSectionVars false in
/-- **Standard result.** Local Tate duality in degrees `(2, 0)`, for modules coming from
`G_{K,S}`. Let `K` be a number field, `S` a finite set of rational primes, `M` a finite discrete
`G_{K,S}`-module whose order has its prime factors in `S`, and `M^D = Hom(M, μ_{#M}(K_S))` its
Cartier dual (`μ_{#M}(K_S)` is all of `μ_{#M}(K̄)`, as `K_S` contains the roots of unity of order
prime to the primes outside `S`). Let `L` be a finite extension of `ℚ_p` and `ι : K̄ → L̄` a
homomorphism over `K`, through which `G_L` acts on `M`, `M^D` and `μ_{#M}` (`decompHomS ι`). Then
* the cup product of the evaluation pairing `M × M^D → μ_{#M}` (`cartierPairing`),
  `H²(L, M) → Hom(H⁰(L, M^D), H²(L, μ_{#M}))`, is bijective;
* `H²(L, μ_{#M})` is cyclic of order `#M`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Corollary 2.3,
p. 34 (for `r = 2`), and Theorem 1.8 with Theorem 2.1 for `H²(L, μ_n) = Br(L)[n] ≅ ℤ/n`.

The project has local Tate duality for a nonarchimedean local field `F` with its topology, on the
explicit low-degree cochain model with coefficients `μₙ = KummerCoeff F n`:
`TauCeti.ClassFieldTheory.dualityMap0_kummerCoeff_bijective`, `dualityMap1_kummerCoeff_bijective`
and `dualityMap2_kummerCoeff_bijective` (`Ported/TauCeti/ClassFieldTheory/Local/
DualityFiniteModule.lean`), with `H²(G_F, μₙ) ≃ ℤ/n` (`TauCeti.ClassFieldTheory.h2MuEquivZMod`).
This statement is the transfer of `dualityMap2_kummerCoeff_bijective` and `h2MuEquivZMod` to `L`
(with the topology of a finite extension of `ℚ_p`), to continuous cohomology, and to coefficients
restricted from `G_{K,S}` along `decompHomS ι`. Searched Mathlib, TauCeti and openai/math for
local duality on Mathlib's `continuousCohomology`: none.
Proof: from `bijective_cup_two_zero_res_of_kummerCoeff`,
`nonempty_continuousCohomology_two_res_addEquiv_zmod` and
`exists_addEquiv_fixedPoints_ramKernel_kummerCoeff`. -/
theorem bijective_cup_two_zero_and_card_h2_rootsOfUnity (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [CharZero L] [Algebra K L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (ι : Kb →ₐ[K] AlgebraicClosure L) :
    Function.Bijective (((cartierPairing K Kb (S : Set ℕ) M).res
        (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)).cup 2 0) ∧
      Nat.card (continuousCohomology 2 (TopRep.res
        (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)
        (ofDiscreteModule ℤ (GalS K Kb S)
          (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb (Nat.card M)))))) =
        Nat.card M ∧
      IsAddCyclic (continuousCohomology 2 (TopRep.res
        (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup L →* GalS K Kb S)
        (ofDiscreteModule ℤ (GalS K Kb S)
          (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb (Nat.card M)))))) := by
  let : ValuativeRel L := finiteExtensionValuativeRel ℚ_[p] L
  let : TopologicalSpace L := finiteExtensionNormedFieldTopology ℚ_[p] L
  have : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  have hn : Nat.card M ≠ 0 := Nat.card_pos.ne'
  have hnL : IsUnit ((Nat.card M : ℕ) : L) := (Nat.cast_ne_zero.mpr hn).isUnit
  obtain ⟨j, hj⟩ := exists_addEquiv_fixedPoints_ramKernel_kummerCoeff K Kb (S : Set ℕ) hn hS ι
  obtain ⟨e⟩ := nonempty_continuousCohomology_two_res_addEquiv_zmod (decompHomS ι (S : Set ℕ))
    hnL j hj
  refine ⟨bijective_cup_two_zero_res_of_kummerCoeff (decompHomS ι (S : Set ℕ)) hnL j hj M
    fun _ ↦ card_nsmul_eq_zero', ?_, ?_⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  · exact isAddCyclic_of_surjective e.symm e.symm.surjective

end SectionConjecture.Standard
