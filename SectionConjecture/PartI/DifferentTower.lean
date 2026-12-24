import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.Trace.Basic
import SectionConjecture.Foundations.CpExtensions

/-!
# Norms and traces in the comparison of differents

In Lemma 2.2 (draft §2, `intnorms.tex` l.200–208), the map from `L` to `EσL` depends
on the chosen embedding `σ`. We measure norms on the two fields using independent
embeddings into `ℂ_[p]`.
-/

namespace SectionConjecture.CpExt

variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra ℚ_[p] M]
  [FiniteDimensional ℚ_[p] M]

/-- In Lemma 2.2 (draft §2, `intnorms.tex` l.201–208), every `ℚ_[p]`-embedding of a
finite extension into `ℂ_[p]` induces the same norm. -/
theorem norm_algHom_eq (σ σ' : M →ₐ[ℚ_[p]] ℂ_[p]) (y : M) : ‖σ y‖ = ‖σ' y‖ := by
  have h (ρ : M →ₐ[ℚ_[p]] ℂ_[p]) : ‖ρ y‖ = spectralNorm ℚ_[p] M y := by
    let : NormedField M := NormedField.induced M ℂ_[p] ρ ρ.injective
    let : NormedAlgebra ℚ_[p] M := NormedAlgebra.induced ℚ_[p] M ℂ_[p] ρ
    exact NormedAlgebra.norm_eq_spectralNorm ℚ_[p] y
  exact (h σ).trans (h σ').symm

variable {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra K M] [IsScalarTower ℚ_[p] K M]

/-- The trace in either tower of Lemma 2.2 (draft §2, `intnorms.tex` l.204–208)
does not increase the norm, even when `σ` does not extend `τ`. -/
theorem norm_trace_le (τ : K →ₐ[ℚ_[p]] ℂ_[p]) (σ : M →ₐ[ℚ_[p]] ℂ_[p]) (y : M) :
    ‖τ (Algebra.trace K M y)‖ ≤ ‖σ y‖ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ_[p] K M
  let : Algebra K ℂ_[p] := τ.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] K ℂ_[p] := .of_algHom τ
  change ‖algebraMap K ℂ_[p] (Algebra.trace K M y)‖ ≤ ‖σ y‖
  rw [trace_eq_sum_embeddings]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun ρ _ ↦
    (norm_algHom_eq (ρ.restrictScalars ℚ_[p]) σ y).le

/-- The inverse different in `CpExt.different` is bounded for each extension in the
two towers of Lemma 2.2 (draft §2, `intnorms.tex` l.74–86 and l.204–208). -/
theorem norm_le_of_trace_mul_le_one (τ : K →ₐ[ℚ_[p]] ℂ_[p]) (σ : M →ₐ[ℚ_[p]] ℂ_[p])
    (x : M) (h : ∀ y : M, ‖σ y‖ ≤ 1 → ‖τ (Algebra.trace K M (x * y))‖ ≤ 1) :
    ‖σ x‖ ≤ ‖((p * Module.finrank K M : ℕ) : ℂ_[p])⁻¹‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero]
    exact norm_nonneg _
  apply le_of_not_gt
  intro hlt
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ_[p] K M
  have hd : (Module.finrank K M : K) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let c := ((p * Module.finrank K M : ℕ) : K)⁻¹
  have hy : ‖σ (algebraMap K M c / x)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    simpa only [c, map_inv₀, map_natCast] using hlt.le
  have htrace : Algebra.trace K M (algebraMap K M c) = (p : K)⁻¹ := by
    rw [Algebra.trace_algebraMap, nsmul_eq_mul]
    unfold c
    rw [Nat.cast_mul, mul_inv_rev, mul_inv_cancel_left₀ hd]
  have hxy := h _ hy
  rw [mul_div_cancel₀ _ hx, htrace, map_inv₀, map_natCast, norm_inv,
    ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p, inv_inv] at hxy
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact hp.not_ge hxy

end SectionConjecture.CpExt
