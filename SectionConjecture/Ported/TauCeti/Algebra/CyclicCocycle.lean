/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.FieldTheory.GaloisCohomology.Cyclic
import SectionConjecture.Ported.TauCeti.ContCohomology.CarryCocycle

/-!
# The cyclic cocycle

Adapted from `TauCeti/Algebra/CrossedProduct/Cyclic.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`. Upstream, the cyclic cocycle is a crossed-product
`TauCeti.TwoCocycle`, whose module is not compiled at the pinned revision; here it is the
underlying function, with its cocycle identity.

Let `L` be a commutative `K`-algebra and `g` a generator of `Aut_K(L)`. The **cyclic cocycle**
`TauCeti.cyclicCocycle hg b` of `b ∈ Kˣ` is `b` raised to the carry
`TauCeti.ContCohomology.characterCarry χ` of the character `χ` of `Aut_K(L)` sending `g` to
`1 / orderOf g`, so its cocycle identity is that of the carry
(`TauCeti.ContCohomology.characterCarry_mul_add`). At `(gⁱ, gʲ)` with `0 ≤ i, j < orderOf g` it is
`b` if `i + j ≥ orderOf g` and `1` otherwise (`TauCeti.cyclicCocycle_pow`). For a finite field
extension `L/K`, its class in `H²(Gal(L/K), Lˣ)` is the class `TauCeti.cyclicClass` of `b` at `g`
(`TauCeti.H2π_cyclicCocycle`).

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §2.5 and §4.7.
-/

noncomputable section

namespace TauCeti

open ContCohomology groupCohomology

section Cocycle

variable {K L : Type*} [CommSemiring K] [CommRing L] [Algebra K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- **The cyclic cocycle** of `b ∈ Kˣ` at a generator `g` of `Aut_K(L)`: `b` raised to the carry of
the character of `Aut_K(L)` sending `g` to `1 / orderOf g`. -/
def cyclicCocycle (b : Kˣ) : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ := fun p ↦
  Units.map (algebraMap K L : K →* L) b ^ characterCarry
    (MonoidHom.toAdditiveLeft (monoidHomOfForallMemZpowers hg
      (g' := .ofAdd ((1 / orderOf g : ℚ) : AddCircle (1 : ℚ))) (by
        -- the class of `1 / orderOf g` has order `orderOf g`, or is `0` if `orderOf g = 0`
        rcases (orderOf g).eq_zero_or_pos with h | h
        · simp [h]
        · rw [orderOf_ofAdd_eq_addOrderOf, AddCircle.addOrderOf_period_div h]))) p.1 p.2

/-- The cyclic cocycle satisfies the multiplicative cocycle identity. -/
theorem isMulCocycle₂_cyclicCocycle (b : Kˣ) : IsMulCocycle₂ (cyclicCocycle hg b) := by
  intro σ τ ρ
  -- `b` is fixed by `Aut_K(L)`, and the carry is an integer `2`-cocycle
  have hb (σ : L ≃ₐ[K] L) : σ • Units.map (algebraMap K L : K →* L) b =
      Units.map (algebraMap K L : K →* L) b :=
    Units.ext (AlgEquiv.commutes σ b)
  simp only [cyclicCocycle, smul_zpow', hb, ← zpow_add, characterCarry_mul_add]

/-- **The values of the cyclic cocycle**: for `0 ≤ i, j < orderOf g`, the cyclic cocycle of `b` at
`(gⁱ, gʲ)` is `b` if `i + j ≥ orderOf g` and `1` otherwise. -/
theorem cyclicCocycle_pow (b : Kˣ) {i j : ℕ} (hi : i < orderOf g) (hj : j < orderOf g) :
    cyclicCocycle hg b (g ^ i, g ^ j) =
      if orderOf g ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1 := by
  simp only [cyclicCocycle]
  -- the character sends `gᵏ` to `k / orderOf g`
  rw [characterCarry_eq_ite _ hi hj ?_ ?_]
  · split_ifs <;> simp
  all_goals simp [div_eq_mul_inv]

end Cocycle

section Cohomology

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {g : L ≃ₐ[K] L}
  (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- **The cyclic cocycle represents the cyclic class**: the class of the cyclic cocycle of `b` in
`H²(Gal(L/K), Lˣ)` is the class `TauCeti.cyclicClass` of `b` at `g`, the image of `b` under
two-periodicity of the cohomology of the cyclic group `Gal(L/K)`. -/
theorem H2π_cyclicCocycle (b : Kˣ) :
    H2π (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ)
        (cocyclesOfIsMulCocycle₂ (isMulCocycle₂_cyclicCocycle hg b)) =
      cyclicClass hg (Additive.ofMul b) :=
  -- the carrier of the representation is `Additive Lˣ` only up to unfolding
  -- `Rep.ofMulDistribMulAction`, so `toMul_ofMul` does not fire; the value is that of the cocycle
  H2π_eq_cyclicClass hg _ b fun _ _ hi hj ↦ cyclicCocycle_pow hg b hi hj

end Cohomology

end TauCeti
