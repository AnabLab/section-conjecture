import SectionConjecture.PartI.DifferentTower

/-!
# Traces through the inverse different

The bound `eq:diffmet` (draft §2, `intnorms.tex` l.74–86) for traces comes from the inverse
different `{z ∈ M : ‖Tr_{M/E}(z y)‖ ≤ 1 for all y ∈ M with ‖y‖ ≤ 1}`, whose supremum of norms is
`p^{∂(M/E)}` (`CpExt.different`; J.-P. Serre, *Local Fields*, Springer, 1979, Chapter III).

* `CpExt.norm_mul_norm_trace_le`: an element `z` of the inverse different gives
  `‖z‖ ‖Tr_{M/E} x‖ ≤ p ‖x‖` for every `x ∈ M`.
* `CpExt.rpow_different_le_of_norm_le`: a bound for the norms on the inverse different bounds
  `p^{∂(M/E)}`. This is the converse of `CpExt.norm_le_rpow_of_different_le`.

Together they give `eq:diffmet` with `1` in place of `1/e_E`, as
`PartI.norm_trace_le_of_different` in `PartI/TraceEstimates.lean`.
-/

namespace SectionConjecture.CpExt

variable (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [Algebra E ℂ_[p]]

/-- An element `z` of the inverse different of `M/E` bounds every trace (draft §2,
`intnorms.tex` l.74–86): `‖z‖ ‖Tr_{M/E} x‖ ≤ p ‖x‖`. Choose `n ∈ ℤ` with
`p^n ≤ ‖x‖ / ‖z‖ < p^(n+1)`. Then `y = p^(n+1) x / z` has `‖y‖ ≤ 1`, so the trace
`p^(n+1) Tr_{M/E} x` of `z y` has norm at most one, and `‖Tr_{M/E} x‖ ≤ p^(n+1) ≤ p ‖x‖ / ‖z‖`.
No uniformizer of `E` is needed, since the powers of `p` lie in `E`. -/
theorem norm_mul_norm_trace_le (M : IntermediateField E ℂ_[p]) {z : M}
    (hz : ∀ y : M, ‖(y : ℂ_[p])‖ ≤ 1 → ‖algebraMap E ℂ_[p] (Algebra.trace E M (z * y))‖ ≤ 1)
    (x : M) :
    ‖(z : ℂ_[p])‖ * ‖algebraMap E ℂ_[p] (Algebra.trace E M x)‖ ≤ p * ‖(x : ℂ_[p])‖ := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp
  rcases eq_or_ne (z : ℂ_[p]) 0 with hz0 | hz0
  · rw [hz0, norm_zero, zero_mul]
    positivity
  rcases eq_or_ne (x : ℂ_[p]) 0 with hx0 | hx0
  · rw [show x = 0 from Subtype.ext hx0, map_zero, map_zero, norm_zero, mul_zero]
    positivity
  have hzpos := norm_pos_iff.2 hz0
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (div_pos (norm_pos_iff.2 hx0) hzpos) hp
  rw [le_div_iff₀ hzpos] at hn1
  rw [div_lt_iff₀ hzpos] at hn2
  have hc : ‖algebraMap E ℂ_[p] ((p : E) ^ (n + 1))‖ = ((p : ℝ) ^ (n + 1))⁻¹ := by
    rw [map_zpow₀, map_natCast, norm_zpow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]),
      norm_algebraMap', Padic.norm_p, inv_zpow]
  have h := hz (algebraMap E M ((p : E) ^ (n + 1)) * x / z) (by
    rw [IntermediateField.coe_div, IntermediateField.coe_mul,
      IntermediateField.coe_algebraMap_apply, norm_div, norm_mul, hc, div_le_one hzpos,
      inv_mul_le_iff₀ (zpow_pos hp0 _)]
    exact hn2.le)
  rw [mul_div_cancel₀ _ fun h ↦ hz0 (by simp [h]), LinearMap.map_algebraMap_mul,
    Algebra.algebraMap_self, RingHom.id_apply, map_mul, norm_mul, hc,
    inv_mul_le_iff₀ (zpow_pos hp0 _), mul_one, zpow_add_one₀ hp0.ne'] at h
  calc ‖(z : ℂ_[p])‖ * ‖algebraMap E ℂ_[p] (Algebra.trace E M x)‖
      ≤ ‖(z : ℂ_[p])‖ * (p ^ n * p) := by gcongr
    _ = p * (p ^ n * ‖(z : ℂ_[p])‖) := by ring
    _ ≤ p * ‖(x : ℂ_[p])‖ := by gcongr

variable [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [IsScalarTower ℚ_[p] E ℂ_[p]]

/-- If every element of the inverse different of `M/E` has norm at most `B`, then
`p^{∂(M/E)} ≤ B` (draft §2, `intnorms.tex` l.74–75): `p^{∂(M/E)}` is the supremum of these
norms, and one lies in the inverse different since traces do not increase norms
(`CpExt.norm_trace_le`). The converse of `CpExt.norm_le_rpow_of_different_le`. -/
theorem rpow_different_le_of_norm_le (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M]
    {B : ℝ} (hB : ∀ z : M, (∀ y : M, ‖(y : ℂ_[p])‖ ≤ 1 →
      ‖algebraMap E ℂ_[p] (Algebra.trace E M (z * y))‖ ≤ 1) → ‖(z : ℂ_[p])‖ ≤ B) :
    (p : ℝ) ^ different p E M ≤ B := by
  have : FiniteDimensional ℚ_[p] M := Module.Finite.trans E M
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set N := (fun x : M ↦ ‖(x : ℂ_[p])‖) '' {x : M | ∀ y : M, ‖(y : ℂ_[p])‖ ≤ 1 →
    ‖algebraMap E ℂ_[p] (Algebra.trace E M (x * y))‖ ≤ 1}
  have h1 : (1 : ℝ) ∈ N := by
    refine ⟨1, fun y hy ↦ ?_, by simp⟩
    rw [one_mul]
    exact (norm_trace_le (IsScalarTower.toAlgHom ℚ_[p] E ℂ_[p])
      (M.val.restrictScalars ℚ_[p]) y).trans hy
  have hNB : ∀ b ∈ N, b ≤ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact hB z hz
  have hS : 0 < sSup N := zero_lt_one.trans_le (le_csSup ⟨B, hNB⟩ h1)
  change (p : ℝ) ^ Real.logb p (sSup N) ≤ B
  rw [Real.rpow_logb (zero_lt_one.trans hp) hp.ne' hS]
  exact csSup_le ⟨1, h1⟩ hNB

end SectionConjecture.CpExt
