import SectionConjecture.Curves.LineInertia
import SectionConjecture.PartI.PointSectionSurj
import SectionConjecture.Standard.InertiaResidueLift
import SectionConjecture.Standard.LocalDivisionAlgebra
import SectionConjecture.Standard.SectionBrauer

/-!
# A valuation detected by a section

Theorem 25 of Pop and Stix, arXiv:1111.1354v1, §4.5, pp. 16–17. A section of
the fundamental group of a p-adic curve sends an `ℓ`-Sylow subgroup of `G_k` into
a decomposition group of a valuation of `K̃` over the p-adic valuation, and the
`ℓ`-Sylow subgroup of inertia into its inertia group.

The proof follows Pop and Stix. A central division algebra `D` of degree `ℓ` over `k`
represents a class of order `ℓ` in `Br(k)`. It survives in the function field of the
decomposition pro-cover (Proposition 24), hence in a henselisation (Theorem 20). Adjusting the
valuation and passing to a subfield `L` gives a decomposition group `H` in which inertia over
`k` is inertia (proof of (ii)). The degree argument puts an `ℓ`-Sylow subgroup of `G_k` in the
image of `H` (proof of (i)), and residue automorphisms lift to inertia.
-/

namespace SectionConjecture.Standard

open _root_.ValuationSubring

/-- **Standard result.** F. Pop and J. Stix, *Arithmetic in the fundamental
group of a p-adic curve: On the p-adic section conjecture for curves*,
arXiv:1111.1354v1, Theorem 25 (§4.5, pp. 16–17), for a curve of genus at least
2 as in their main result (§1.5.3). Let `s` be a section and `ℓ ≠ p` a prime.
There is a valuation `w̃` of `K̃` over the p-adic valuation `v` of `k` such that
(i) `s(G_{k,ℓ}) ⊆ D_{w̃}` and (ii) `s(I_{k,ℓ}) ⊆ I_{w̃}`, where `G_{k,ℓ}` is an
`ℓ`-Sylow subgroup of `G_k` and `I_{k,ℓ} = G_{k,ℓ} ∩ I_k`.

Here `w̃` is given by a valuation subring `W` of `Ω` that prolongs it; the
decomposition and inertia groups of `w̃` in `π₁` are the images of those of `W`.
`W` lies over `v` because it contains `ℤ_p` and not `1/p`. The subgroup `P` is
closed and maps onto an `ℓ`-Sylow subgroup of every finite quotient of `G_k`,
that is, it is an `ℓ`-Sylow subgroup of the profinite group `G_k`. The inertia
group `I_k` of `k` is that of the restriction of `W` to `k̄`, the unique
valuation of `k̄` over `v`. The proof uses the Brauer group of the
decomposition pro-cover (Theorem 20 and Proposition 24).

Searched Mathlib, openai/math and the other pinned dependencies for Pop–Stix,
the Brauer group of p-adic curves and valuations attached to sections. This
needs further decomposition. -/
theorem pop_stix_detecting_valuation (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    let A := {x : Ω F | ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ x = algebraMap k (Ω F) (algebraMap ℚ_[p] k a)}
    ∃ W : ValuationSubring (Ω F), A ⊆ (W : Set (Ω F)) ∧ (p : Ω F)⁻¹ ∉ W ∧
      ∃ P : Subgroup (GK k F), IsClosed (P : Set (GK k F)) ∧
        (∀ U : OpenNormalSubgroup (GK k F), ∃ Q : Sylow ℓ (GK k F ⧸ U.toSubgroup),
          P.map (QuotientGroup.mk' U.toSubgroup) = Q) ∧
        (∀ g ∈ P, ∃ τ ∈ decompositionSubgroup F W, (τ : Pi1 k F) = s.toHom g) ∧
        ∀ g ∈ P, g ∈ (inertiaSubgroup k (W.comap (algebraMap (Kbar k F) (Ω F)))).map
            (Subgroup.subtype _) →
          ∃ τ ∈ inertiaSubgroup F W, ((τ : Gal(Ω F / F)) : Pi1 k F) = s.toHom g := by
  intro A
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨D, _, _, _, _, hD⟩ :=
    exists_centralDivisionAlgebra_finrank_eq_sq p k ℓ (Fact.out : ℓ.Prime).pos
  have hM := isDomain_tensor_fixedField_sectionPreimage p k F hF hg s ℓ hℓ D hD
  obtain ⟨W, hAW, hpW, hW⟩ :=
    exists_valuation_isDomain_tensor_decompositionField p k F hF _ ℓ D hD hM
  obtain ⟨W', hAW', hpW', H, hHc, hHD, hHs, hHdom, hHres⟩ :=
    exists_residue_detecting_subgroup p k F hF hg s ℓ hℓ D hD W hAW hpW hW
  obtain ⟨P, hPc, hPs, hPH⟩ :=
    exists_sylow_le_map_res_of_isDomain_tensor p k F ℓ D hD H hHc hHdom
  have hsec (τ : Gal(Ω F / F)) (hτ : τ ∈ H) : (τ : Pi1 k F) = s.toHom (res k F τ) := by
    obtain ⟨g, hg⟩ := mem_sectionPreimage.mp (hHs hτ)
    rw [← hg, s.isSection g τ hg.symm]
  refine ⟨W', ?_, hpW', P, hPc, hPs, ?_, ?_⟩
  · rintro x ⟨a, ha, rfl⟩
    exact hAW' a ha
  · intro g hg
    obtain ⟨τ, hτ, rfl⟩ := hPH g hg
    exact ⟨τ, hHD hτ, hsec τ hτ⟩
  · intro g hg hgI
    obtain ⟨τ, hτ, rfl⟩ := hPH g hg
    obtain ⟨g', hg'I, hg'⟩ := Subgroup.mem_map.mp hgI
    have hK (x : Ω F) (hx : x ∈ Kbar k F) (hxW : x ∈ W') : τ x - x ∈ W'.nonunits := by
      let y : Kbar k F := ⟨x, hx⟩
      have hy : y ∈ W'.comap (algebraMap (Kbar k F) (Ω F)) := hxW
      have h1 := (mem_inertiaSubgroup_iff_sub_mem_nonunits g').mp hg'I ⟨y, hy⟩
      have hc : algebraMap (Kbar k F) (Ω F) (g'.val y - y) = τ x - x := by
        rw [map_sub]
        change ((g'.val y : Kbar k F) : Ω F) - x = τ x - x
        rw [show (g'.val : GK k F) = res k F τ from hg', res_apply_coe]
      rw [mem_nonunits_iff_or] at h1 ⊢
      rcases h1 with h1 | h1
      · left
        rw [← hc]
        exact (map_eq_zero _).mpr h1
      · right
        intro h2
        apply h1
        change algebraMap (Kbar k F) (Ω F) (g'.val y - y)⁻¹ ∈ W'
        rwa [map_inv₀, hc]
    obtain ⟨τ', hτ'I, hτ'⟩ := exists_mem_inertiaSubgroup_inv_mul_mem_fixingSubgroup
      (IntermediateField.fixedField (inertiaKernel k F)) W' τ (hHD hτ) (hHres τ hτ hK)
    refine ⟨τ', hτ'I, ?_⟩
    rw [← hsec τ hτ]
    have hclosed : (IntermediateField.fixedField (inertiaKernel k F)).fixingSubgroup =
        inertiaKernel k F :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_topologicalClosure _⟩
    have hN : τ⁻¹ * (τ' : Gal(Ω F / F)) ∈ inertiaKernel k F := hclosed ▸ hτ'
    exact (QuotientGroup.eq.mpr hN).symm

end SectionConjecture.Standard
