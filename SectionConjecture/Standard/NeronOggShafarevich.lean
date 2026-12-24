import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.AbelianVarieties.PrimeToPReduction

/-!
# The criterion of Néron–Ogg–Shafarevich

An abelian variety `A` over a field `K` with a discrete valuation ring `O` has good reduction
over `O` if the inertia group acts trivially on the `ℓ`-power torsion points of `A`, for one prime
`ℓ` invertible in the residue field (`hasGoodReduction_of_inertia_fixes_torsion`). Conversely, if
`A` has good reduction, the inertia group acts trivially on the `ℓ`-power torsion points for every
such `ℓ` (`inertia_fixes_torsion_of_hasGoodReduction`).

The inertia group is taken in an algebraic closure `Ω` of `K`, at a valuation subring `W` of `Ω`
lying over `O`: the automorphisms `τ` of `Ω/K` with `τ(W) = W` that act trivially on the residue
field of `W`, as in `AbelianVarieties/GoodReductionGalois.lean`.

Searched Mathlib, TauCeti and openai/math. The elliptic-curves dependency has the converse
direction for Weierstrass curves (`EllipticCurves/Reduction/NeronOggShafarevich.lean`); none has
either direction for abelian varieties.
-/

noncomputable section

open IsLocalRing

namespace SectionConjecture.Standard

/-- **Standard result.** (Néron–Ogg–Shafarevich criterion.) Let `O` be a discrete valuation ring
of a field `K`, `Ω` an algebraic closure of `K`, `W` a valuation subring of `Ω` lying over `O`,
and `ℓ` a prime that is invertible in the residue field of `O`. If every element of the inertia
group of `W` (an automorphism `τ` of `Ω/K` with `τ(W) = W` acting trivially on the residue field
of `W`) fixes every point of `A[ℓ^∞](Ω)`, then the abelian variety `A` has good reduction over
`O`.

S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §7.4, Theorem 5, p. 183,
for any discrete valuation ring: inertia acting trivially on `A[ℓ^n]` for all `n` implies good
reduction. For a perfect residue field this is J.-P. Serre, J. Tate, *Good reduction of abelian
varieties*, Ann. of Math. 88 (1968), 492–517, §1, Theorem 1, (c) ⇒ (a). Searched Mathlib,
TauCeti and openai/math: only the converse, for elliptic curves, is formalized. -/
theorem hasGoodReduction_of_inertia_fixes_torsion {K : Type} [Field K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (W : ValuationSubring Ω) (hW : W.comap (algebraMap K Ω) = O) (A : SAV.AbVar K) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓO : (ℓ : ResidueField O) ≠ 0)
    (h : ∀ τ : Ω ≃ₐ[K] Ω, (∀ x, τ x ∈ W ↔ x ∈ W) → (∀ x ∈ W, W.valuation (τ x - x) < 1) →
      ∀ (n : ℕ) (x : A.Point Ω), ℓ ^ n • x = 0 → A.map (τ : Ω →ₐ[K] Ω) x = x) :
    A.HasGoodReduction O := by
  sorry

/-- **Standard result.** (Néron–Ogg–Shafarevich criterion, necessity.) Let `O` be a discrete
valuation ring of a field `K`, `Ω` an algebraic closure of `K`, `W` a valuation subring of `Ω`
lying over `O`, and `ℓ` a prime that is invertible in the residue field of `O`. If the abelian
variety `A` has good reduction over `O`, then every element of the inertia group of `W` (an
automorphism `τ` of `Ω/K` with `τ(W) = W` acting trivially on the residue field of `W`) fixes
every point of `A[ℓ^∞](Ω)`.

The kernel of `ℓ^n` on the abelian scheme is finite étale over `O`, so reduction maps `A[ℓ^n](Ω)`
injectively and equivariantly to the points of the special fibre over the residue field of `W`,
on which inertia acts trivially. S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*,
Springer, 1990, §7.4, Theorem 5, p. 183 (good reduction implies `A[ℓ^n]` unramified); J.-P. Serre,
J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968), 492–517, §1, Theorem 1,
(a) ⇒ (c). Searched Mathlib, TauCeti and openai/math: only the elliptic-curve case is
formalized (`EllipticCurves/Reduction/NeronOggShafarevich.lean`). -/
theorem inertia_fixes_torsion_of_hasGoodReduction {K : Type} [Field K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (W : ValuationSubring Ω) (hW : W.comap (algebraMap K Ω) = O) (A : SAV.AbVar K)
    (hA : A.HasGoodReduction O) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓO : (ℓ : ResidueField O) ≠ 0)
    (τ : Ω ≃ₐ[K] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) (hI : ∀ x ∈ W, W.valuation (τ x - x) < 1)
    (n : ℕ) (x : A.Point Ω) (hx : ℓ ^ n • x = 0) : A.map (τ : Ω →ₐ[K] Ω) x = x := by
  obtain ⟨𝒜⟩ := hA
  have hunit : IsUnit (ℓ : O) := (residue_ne_zero_iff_isUnit _).mp (by
    simpa only [map_natCast] using hℓO)
  rw [← sub_eq_zero]
  refine 𝒜.eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero hW (m := ℓ ^ n) ?_ ?_ ?_
  · simpa only [Nat.cast_pow] using hunit.pow n
  · rw [smul_sub, ← map_nsmul, hx, map_zero, sub_self]
  · rw [map_sub, 𝒜.reduction_map_of_inertia hW τ hτ hI x, sub_self]

end SectionConjecture.Standard
