import SectionConjecture.Standard.PolarizationKummer

/-!
# A pairing on `T_pA` for which the local Kummer images are isotropic

`exists_topPairing_globalTateRep_isotropic`: an abelian variety `A` over a field `K` of
characteristic zero has a nondegenerate Galois-equivariant pairing `e : T_pA × T_pA → ℤ_p(1)` over
`K̄` whose localizations make the local Kummer images isotropic, at every nonarchimedean local field
`L ⊇ K` of characteristic zero. It is the Weil pairing of a polarization, constructed as the
commutator pairing of the theta groups of an ample line bundle
(`Standard/PolarizationTranslation.lean`, `Standard/PolarizationPairing.lean`); the isotropy is
proved in `Standard/PolarizationKummer.lean`. It is the local input of
`rank_map_kummerCost_add_rank_span_kummer_le` (`Standard/KummerOrthogonality.lean`).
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

Take an ample line bundle `M` on `A` and `e(x, y) = (e_{p^k}(x_k, y_k))_k`, with `e_n` the
commutator pairing of the theta group of `M^n` on `A[n]` (`tatePairing`). This is the Weil pairing
of the polarization of `M`, up to sign (D. Mumford, *Abelian Varieties*, §20 and §23). It is
equivariant, and its left kernel is zero for every ample `M`, whatever the `p`-part of the degree:
some `m ≠ 0`, the same for all `n`, kills the kernel of `e_n`
(`exists_tatePairing_nondegenerate`). Its localization at `L` is the pairing of `M` over `L̄`.

The Kummer cocycles lift to the theta groups of `M^{p^k}`, so their cup product is the coboundary of
a cochain with values in `L̄ˣ` at every level (`exists_unit_cochain`; Yu. Zarhin, *Noncommutative
cohomology and Mumford groups*, Math. Notes 15 (1974), 241–244). By Hilbert 90 these levels detect
classes in `H²(G_L, ℤ_p(1))`, so the cup product is `0` there and not only torsion
(`cup_kummer_eq_zero`). Local duality is not used. -/
theorem exists_topPairing_globalTateRep_isotropic :
    ∃ e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p),
      (∀ x, (∀ y, e.bil x y = 0) → x = 0) ∧
      ∀ (L : Type) [Field L] [Algebra K L] [ValuativeRel L] [TopologicalSpace L]
        [IsNonarchimedeanLocalField L] [CharZero L] (ι : Kb →ₐ[K] AlgebraicClosure L)
        (eL : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p)),
        (∀ x y, eL.bil ((tateComparison ι).hom x) ((tateComparison ι).hom y) =
          (cycloComparison ι).hom (e.bil x y)) →
        ∀ P Q : A.Point L, eL.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  obtain ⟨M, hM⟩ := exists_tatePairing_nondegenerate A
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  refine ⟨⟨tatePairing M Kb p, TateModule.continuous_bilinear _, fun σ x y ↦
    tatePairing_map M σ.toAlgHom x y⟩, hM Kb p, fun L _ _ _ _ _ _ ι eL h ↦
    cup_kummer_eq_zero M eL fun x y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (bijective_mapLinearMap A p ι).surjective x
  obtain ⟨y, rfl⟩ := (bijective_mapLinearMap A p ι).surjective y
  exact (h x y).trans (tatePairing_map M ι x y).symm

end SectionConjecture.Standard
