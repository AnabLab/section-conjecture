import SectionConjecture.LogBound.PointArc.Values

/-!
# Strict receiver slots for all the truncation errors

Trperiod 999–1009. The small errors prescribe full powers in the
completion. Choose their roots without changing any other slot.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointArc

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real

variable {J M : Type} {W : Type} [NormedField W] {e : M → ℕ+} {h : M → ℝ}

/-- Passing to the mesh root preserves a strict depth inequality.
In particular this works for an error equal to zero. -/
theorem strict_of_power {i : M} {u err : W} {D : ℝ}
    (he : u ^ (e i : ℕ) = err) (h₁ : ‖err‖ ≤ exp (-D)) (h₂ : h i < D) :
    ‖u‖ < rad e h i := by
  have h₀ := (e i).pos
  have h₃ : ((e i : ℕ) : ℝ) ≠ 0 := by positivity
  have hr : rad e h i ^ (e i : ℕ) = exp (-h i) := by
    rw [rad, ← exp_nat_mul]
    congr 1
    field_simp
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (rad_pos ..).le h₀.ne').mp
  rw [← norm_pow, he, hr]
  exact h₁.trans_lt (exp_lt_exp.mpr (neg_lt_neg h₂))

/-- Choose only the error slots, retaining time, ramp and all remaining
variables. Their values need only be strict outside the error block. -/
theorem correct [IsAlgClosed W] (a : J ↪ M) (z : M → W) (err : J → W) {D : ℝ}
    (hz : ∀ i, i ∉ Set.range a → ‖z i‖ < rad e h i)
    (he : ∀ j, ‖err j‖ ≤ exp (-D)) (hg : ∀ j, h (a j) < D) :
    ∃ y : M → W, (∀ i, i ∉ Set.range a → y i = z i) ∧
      (∀ j, y (a j) ^ (e (a j) : ℕ) = err j) ∧ ∀ i, ‖y i‖ < rad e h i := by
  choose x hx using fun j => IsAlgClosed.exists_pow_nat_eq (err j) (e (a j)).pos
  let y := Function.extend a x z
  have hy (j : J) : y (a j) = x j := a.injective.extend_apply _ _ j
  have hp (i : M) (hi : i ∉ Set.range a) : y i = z i := Function.extend_apply' _ _ _ hi
  refine ⟨y, hp, fun j => by rw [hy, hx], ?_⟩
  intro i
  by_cases hi : i ∈ Set.range a
  · obtain ⟨j, rfl⟩ := hi
    rw [hy]
    exact strict_of_power (hx j) (he j) (hg j)
  · rw [hp i hi]
    exact hz i hi

end
end SectionConjecture.LogBound.PointArc
