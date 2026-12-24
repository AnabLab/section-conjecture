import Mathlib.FieldTheory.PrimitiveElement

/-!
# Sums over embeddings in a tower

For finite extensions `k ⊆ F ⊆ K` with `K/F` separable and `Ω` algebraically closed, each
`k`-embedding `F → Ω` extends to `[K : F]` embeddings `K → Ω`. So summing a function of `ρ|_F`
over the `k`-embeddings `ρ : K → Ω` gives `[K : F]` times its sum over the `k`-embeddings of `F`
(`sum_algHom_comp_eq_finrank_nsmul`). This is the count behind the tower formula for traces of
points (`CpExt.exists_pointTrace_map_eq_nsmul`, `AbelianVarieties/PointTraceTower.lean`).

Mathlib has the tower formula for the trace of elements (`sum_embeddings_eq_finrank_mul`), but
not for other sums over embeddings. Searched Mathlib, TauCeti and OAI for `algHomEquivSigma` and
sums over restricted embeddings.
-/

namespace SectionConjecture

/-- **Sums over embeddings in a tower.** For finite extensions `k ⊆ F ⊆ K` with `K/F` separable
and `Ω` algebraically closed, summing a function of `ρ|_F` over the `k`-embeddings `ρ : K → Ω`
gives `[K : F]` times its sum over the `k`-embeddings of `F`. -/
theorem sum_algHom_comp_eq_finrank_nsmul {k F K Ω A : Type*} [Field k] [Field F] [Field K]
    [Field Ω] [IsAlgClosed Ω] [Algebra k F] [Algebra k K] [Algebra k Ω] [Algebra F K]
    [IsScalarTower k F K] [FiniteDimensional k F] [FiniteDimensional k K]
    [Algebra.IsSeparable F K] [AddCommMonoid A] (φ : (F →ₐ[k] Ω) → A) :
    ∑ ρ : K →ₐ[k] Ω, φ (ρ.comp (IsScalarTower.toAlgHom k F K)) =
      Module.finrank F K • ∑ θ : F →ₐ[k] Ω, φ θ := by
  have : FiniteDimensional F K := FiniteDimensional.right k F K
  rw [Fintype.sum_equiv algHomEquivSigma (fun ρ ↦ φ (ρ.comp (IsScalarTower.toAlgHom k F K)))
      (fun s ↦ φ s.1) fun ρ ↦ rfl, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  let : Algebra F Ω := θ.toRingHom.toAlgebra
  simp_rw [Finset.sum_const, Finset.card_univ, AlgHom.card F K Ω]

end SectionConjecture
