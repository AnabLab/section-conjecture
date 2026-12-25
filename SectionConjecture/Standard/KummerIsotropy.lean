import SectionConjecture.Standard.TateDuality

/-!
# A pairing on `T_pA` for which the local Kummer images are isotropic

`exists_topPairing_globalTateRep_isotropic`: an abelian variety `A` over a field `K` of
characteristic zero has a nondegenerate Galois-equivariant pairing `e : T_pA × T_pA → ℤ_p(1)` over
`K̄` whose localizations make the local Kummer images isotropic, at every nonarchimedean local field
`L ⊇ K` of characteristic zero. The Weil pairing of a polarization is one, by Tate's local
duality. The project has no Weil pairing on `AbVar` (`exists_topPairing_globalTateRep` transports
openai/math's complex Riemann form), so the property is stated for a pairing that the theorem
provides. It is the local input of `rank_map_kummerCost_add_rank_span_kummer_le`
(`Standard/KummerOrthogonality.lean`).
-/

open TauCeti SAV CategoryTheory

namespace SectionConjecture.Standard

variable {K : Type} [Field K] [CharZero K] (A : AbVar K) (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] (p : ℕ) [Fact p.Prime]

/-- **Standard result.** The Weil pairing of a polarization makes the local Kummer images
isotropic. Let `A` be an abelian variety over a field `K` of characteristic zero. There is a
nondegenerate Galois-equivariant pairing `e : T_pA × T_pA → ℤ_p(1)` over `K̄` such that, for every
nonarchimedean local field `L ⊇ K` of characteristic zero, every `ι : K̄ → L̄` over `K` and the
pairing `eL` over `L` that agrees with `e` along the comparison maps, the cup product of any two
local Kummer classes vanishes: `eL_*(κ(P) ⌣ κ(Q)) = 0` in `H²(G_L, ℤ_p(1))` for `P, Q ∈ A(L)`.

Take a polarization `λ : A → A^∨` over `K` (D. Mumford, *Abelian Varieties*, §6, Application 1, and
§8, Theorem 1) and `e(x, y) = e_{p^∞}(x, λ y)`, with `e_{p^n} : A[p^n] × A^∨[p^n] → μ_{p^n}` the
Weil pairings (Mumford, §20). It is equivariant, and its left kernel is zero for every polarization,
whatever the `p`-part of its degree: `λ(T_pA)` has finite index in `T_pA^∨`, `e_{p^∞}` is perfect
and `ℤ_p(1)` is torsion free (Mumford, §20, §23). Its localization at `L` is the Weil pairing of
`λ_L`, and `λ` commutes with the Kummer maps, so at level `p^n` the cup product is
`κ_A(P) ⌣ κ_{A^∨}(λ Q)` for the Weil pairing. This vanishes: the images of `A(L)/p^n` and
`A^∨(L)/p^n` are exact annihilators of each other under the cup product
`H¹(L, A[p^n]) × H¹(L, A^∨[p^n]) → H²(L, μ_{p^n})` (Tate's local duality; J. S. Milne, *Arithmetic
Duality Theorems*, 2nd ed., Ch. I, §3, in particular I.3.4, for every finite extension of `ℚ_ℓ`,
including `ℓ = p`). Finally, the cup product is `0` in `H²(G_L, ℤ_p(1))` and not only torsion: the
sequence `0 → lim¹_n H¹(L, μ_{p^n}) → H²(G_L, ℤ_p(1)) → lim_n H²(L, μ_{p^n})` is exact, and `lim¹`
vanishes because the groups `H¹(L, μ_{p^n}) = L^×/(L^×)^{p^n}` are finite (J. Tate, *Relations
between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2).

Searched Mathlib, TauCeti and openai/math: openai/math constructs a scheme-theoretic Weil pairing
for abelian schemes with dual data
(`AbelianScheme.CartierDuality.WeilPairing.Construction.KernelCharacters.weilPairing`), but
nothing relates it to `AbVar` and its points, and none has local Tate duality or the local
cohomology of abelian varieties. -/
theorem exists_topPairing_globalTateRep_isotropic :
    ∃ e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p),
      (∀ x, (∀ y, e.bil x y = 0) → x = 0) ∧
      ∀ (L : Type) [Field L] [Algebra K L] [ValuativeRel L] [TopologicalSpace L]
        [IsNonarchimedeanLocalField L] [CharZero L] (ι : Kb →ₐ[K] AlgebraicClosure L)
        (eL : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p)),
        (∀ x y, eL.bil ((tateComparison ι).hom x) ((tateComparison ι).hom y) =
          (cycloComparison ι).hom (e.bil x y)) →
        ∀ P Q : A.Point L, eL.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  sorry

end SectionConjecture.Standard
