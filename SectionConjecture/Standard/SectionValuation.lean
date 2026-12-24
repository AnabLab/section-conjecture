import SectionConjecture.Curves.Pi1
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# A valuation detected by a section

Theorem 25 of Pop and Stix, arXiv:1111.1354v1, §4.5, pp. 16–17. A section of
the fundamental group of a p-adic curve sends an `ℓ`-Sylow subgroup of `G_k` into
a decomposition group of a valuation of `K̃` over the p-adic valuation, and the
`ℓ`-Sylow subgroup of inertia into its inertia group.
-/

namespace SectionConjecture.Standard

open ValuationSubring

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
  sorry

end SectionConjecture.Standard
