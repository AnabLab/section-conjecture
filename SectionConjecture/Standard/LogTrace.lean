import SectionConjecture.Standard.CompactRoots
import Mathlib.LinearAlgebra.Trace
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Basic

/-!
# Trace of a normalized p-adic logarithm

The normalized traces of powers converge to the trace of the logarithm on the
integral lattice. A joint enumeration of eigenvalues gives a second expression
for the same limit.
-/

namespace SectionConjecture.Standard.CompactRoots

open Filter Topology
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]

private theorem tendsto_mul_pow_apply {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M] (f : M →ₗ[ℤ_[p]] ℚ_[p])
    (c : ℕ → M) :
    Tendsto (fun n ↦ (p : ℚ_[p]) ^ n * f (c n)) atTop (𝓝 0) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ_[p] M
  let b : Module.Basis I ℤ_[p] M := Module.Free.chooseBasis ℤ_[p] M
  let : Fintype I := Fintype.ofFinite I
  let C := ∑ i : I, ‖f (b i)‖
  have hC (x : M) : ‖f x‖ ≤ C := by
    rw [← b.sum_repr x, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_smul]
    change ‖((b.repr x i : ℤ_[p]) : ℚ_[p]) * f (b i)‖ ≤ ‖f (b i)‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦ ‖(p : ℚ_[p]) ^ n‖ * C) (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (c n)) (norm_nonneg _)
  · simpa only [norm_zero, zero_mul] using
      ((PadicComplex.LogTheory.tendsto_pow_p p ℚ_[p]).norm.mul_const C)

/-- The trace against the normalized logarithm agrees with the weighted sum of
scalar logarithms computed from the joint eigenvalue enumeration. -/
theorem trace_mul_log_eq_sum {T ι : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [Fintype ι]
    {X L : Module.End ℤ_[p] T}
    (hL : ∀ n : ℕ, Cong (p ^ (2 * n + 1)) (1 + p ^ n • L) (X ^ (p ^ n)))
    (Y : Module.End ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T)) (l μ : ι → ℂ_[p])
    (hl : ∀ i, ‖l i - 1‖ < 1)
    (htrace : algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace ℚ_[p] _ Y) = ∑ i, μ i)
    (hpow : ∀ n : ℕ, algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace ℚ_[p] _
      (Y * (Module.End.baseChangeHom ℤ_[p] ℚ_[p] T X) ^ n)) =
      ∑ i, μ i * l i ^ n) :
    algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace ℚ_[p] _
      (Y * Module.End.baseChangeHom ℤ_[p] ℚ_[p] T L)) =
      ∑ i, μ i * PadicComplex.log (l i) := by
  let V := ℚ_[p] ⊗[ℤ_[p]] T
  let φ := Module.End.baseChangeHom ℤ_[p] ℚ_[p] T
  let a := algebraMap ℚ_[p] ℂ_[p]
  let f : Module.End ℤ_[p] T →ₗ[ℤ_[p]] ℚ_[p] :=
    (((LinearMap.trace ℚ_[p] V).comp (LinearMap.mulLeft ℚ_[p] Y)).restrictScalars ℤ_[p]).comp
      φ.toLinearMap
  have hf (x : Module.End ℤ_[p] T) : f x = LinearMap.trace ℚ_[p] V (Y * φ x) := rfl
  let F : ℕ → ℂ_[p] := fun n ↦ a (f (X ^ (p ^ n)) - f 1) / (p : ℂ_[p]) ^ n
  choose c hc using hL
  have hF (n : ℕ) : F n = a (f L + p ^ n • f (p • c n)) := by
    have hdiff : f (X ^ (p ^ n)) - f 1 = p ^ n • (f L + p ^ n • f (p • c n)) := by
      rw [hc, map_add, map_add, map_nsmul, map_nsmul, add_assoc, add_sub_cancel_left,
        smul_add, map_nsmul, ← mul_smul, ← mul_smul, ← pow_add, ← pow_succ,
        show n + n + 1 = 2 * n + 1 by omega]
    change a (f (X ^ (p ^ n)) - f 1) / (p : ℂ_[p]) ^ n = _
    rw [hdiff, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ_[p], Nat.cast_pow, smul_eq_mul,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]
  have hintegral : Tendsto F atTop (𝓝 (a (f L))) := by
    have hsmall := tendsto_mul_pow_apply f (fun n ↦ p • c n)
    have hsum : Tendsto (fun n ↦ f L + (p : ℚ_[p]) ^ n * f (p • c n))
        atTop (𝓝 (f L)) := by
      simpa only [add_zero] using hsmall.const_add (f L)
    refine ((continuous_algebraMap ℚ_[p] ℂ_[p]).continuousAt.tendsto.comp hsum).congr ?_
    intro n
    change a (f L + (p : ℚ_[p]) ^ n * f ((p : ℕ) • c n)) = F n
    rw [hF n, ← Nat.cast_pow, nsmul_eq_mul (p ^ n) (f ((p : ℕ) • c n))]
  have hlog (i : ι) : PadicComplex.LogTheory.localLog (l i) = PadicComplex.log (l i) := by
    have h := PadicComplex.hasSum_log (hl i)
    rw [show 1 + (l i - 1) = l i by ring] at h
    exact h.tsum_eq
  have hterm (i : ι) :
      Tendsto (fun n : ℕ ↦ μ i * ((l i ^ (p ^ n) - 1) / (p : ℂ_[p]) ^ n))
        atTop (𝓝 (μ i * PadicComplex.log (l i))) := by
    rw [← hlog i]
    exact (PadicComplex.LogTheory.tendsto_localLog p (hl i)).const_mul (μ i)
  have heigen : Tendsto F atTop (𝓝 (∑ i, μ i * PadicComplex.log (l i))) := by
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ hterm i).congr ?_
    intro n
    change _ = a (f (X ^ (p ^ n)) - f 1) / (p : ℂ_[p]) ^ n
    rw [map_sub, hf, hf, map_pow, map_one, mul_one]
    change _ = (a (LinearMap.trace ℚ_[p] _ (Y * φ X ^ (p ^ n))) -
      a (LinearMap.trace ℚ_[p] _ Y)) / (p : ℂ_[p]) ^ n
    rw [hpow, htrace, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact tendsto_nhds_unique hintegral heigen

end SectionConjecture.Standard.CompactRoots
