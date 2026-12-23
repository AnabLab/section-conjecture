import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.FieldTheory.Minpoly.Basic

/-!
# S2a. Liouville's inequality

A nonzero algebraic number `α` of degree `d` satisfies `log |α| ≥ -d h(α)`, where `h` is
the absolute logarithmic Weil height (openai/math's `Arith.height`).

Proof: `h(α) = h(α⁻¹)` (product formula) and `|σ β| ≤ exp(d h(β))` for every embedding
(`Arith.Emb.abv_le`). Reference: Waldschmidt, *Diophantine approximation on linear
algebraic groups*, Springer (2000), §3.5 (Liouville's inequality); Bombieri–Gubler,
*Heights in Diophantine Geometry*, Prop. 1.5.15.
-/

namespace SectionConjecture.Masser

open OAI.NumberTheory.Transcendence

/-- **Liouville's inequality.** -/
theorem neg_mul_height_le_log_norm {α : ℂ} (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) :
    -((minpoly ℚ α).natDegree : ℝ) * Arith.height α ≤ Real.log ‖α‖ := by
  have hmem : α ∈ qbar := mem_algebraicClosure_iff.mpr hα
  set β : qbar := ⟨α, hmem⟩
  have hβ0 : β ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have h := Arith.le_norm_map (qbar.val : qbar →+* ℂ) hβ0
  have hval : (qbar.val : qbar →+* ℂ) β = α := rfl
  have hh : Arith.height β = Arith.height α := by
    rw [← Arith.height_map (qbar.val : qbar →+* ℂ) β, hval]
  have hm : minpoly ℚ β = minpoly ℚ α := by
    rw [← minpoly.algHom_eq qbar.val qbar.val.injective β]
    rfl
  rw [hval, hh, hm] at h
  rw [neg_mul]
  exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr h0)).mpr h

end SectionConjecture.Masser
