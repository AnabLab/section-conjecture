import SectionConjecture.LogBound.Realization.Replication

/-!
# Errors on the discarded lifts

Theorem 19.1 (§19.1, §23.8, trsync.tex 112–155) and Appendix A (eq:realucal).
The products used in the rank computation determine the distances on good lifts.
The book of complex tests uses the full population. A bounded discrepancy on the
other lifts costs the square root of their missing mass times the uniform bound.
The estimate applies separately to each of the two enumerations.
-/

namespace SectionConjecture.LogBound.Realization.Lifts

noncomputable section

open Filter Topology Flags MeasuredFlags
open scoped Classical

attribute [local instance] Lifts.finite

variable {h d i n : ℕ} {D : Lifts h d}

/-- The mean of any squared error depending on the lift alone is independent of
the marking and window enumeration. -/
theorem Repetition.meanSq_comp (b : D.Repetition i n) (f : D.Γ i → ℝ) :
    meanSq (f ∘ b.index) = ∑ a, D.law.weight i a * f a ^ 2 := by
  rw [meanSq, ← Finset.sum_fiberwise _ b.index]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∑ _j ∈ Finset.univ.filter (fun j => b.index j = a), (n : ℝ)⁻¹ * f a ^ 2 := by
      exact Finset.sum_congr rfl fun j hj => by rw [Function.comp_apply, (Finset.mem_filter.mp hj).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, b.frequency]

/-- A uniform error bound on good lifts and a second bound elsewhere. -/
theorem Repetition.meanSq_le_loss (b : D.Repetition i n) (f : D.Γ i → ℝ) {ρ C : ℝ}
    (hg : ∀ a ∈ D.good i, |f a| ≤ ρ) (hb : ∀ a ∉ D.good i, |f a| ≤ C) :
    meanSq (f ∘ b.index) ≤ ρ ^ 2 + D.law.loss D.good i * C ^ 2 := by
  rw [b.meanSq_comp, Population.loss, Finset.sum_mul,
    ← one_mul (ρ ^ 2), ← D.law.total i, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := D.law.nonneg i a
  split_ifs with ha
  · rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hg a ha) 2) h
  · refine le_add_of_nonneg_of_le (mul_nonneg h (sq_nonneg _)) (mul_le_mul_of_nonneg_left ?_ h)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb a ha) 2

/-- Transfer a source comparison to the distances of the rank calculation, with
one tail for every repetition, source reading and choice of targets. -/
theorem eventually_transfer {l : Filter ℕ} (hl : Tendsto (D.law.loss D.good) l (𝓝 0))
    {ρ ξ : ℝ} (hρ : 0 ≤ ρ) (hξ : ρ < ξ) (C : ℝ) :
    ∀ᶠ i in l, ∀ (n : ℕ) (b : D.Repetition i n) (y : Fin n → ℝ) (x x' : D.Γ i → ℝ),
      (∀ a ∈ D.good i, |x' a - x a| ≤ ρ) → (∀ a ∉ D.good i, |x' a - x a| ≤ C) →
        rms (y - x ∘ b.index) ≤ rms (y - x' ∘ b.index) + ξ := by
  have ht := (hl.mul_const (C ^ 2)).const_add (ρ ^ 2)
  rw [zero_mul, add_zero] at ht
  have hlt : ρ ^ 2 < ξ ^ 2 := pow_lt_pow_left₀ hξ hρ (by decide : 2 ≠ 0)
  filter_upwards [ht.eventually (ge_mem_nhds hlt)] with i hi n b y x x' hg hb
  have hf : rms ((x' - x) ∘ b.index) ≤ ξ :=
    Real.sqrt_le_iff.mpr ⟨hρ.trans hξ.le, (b.meanSq_le_loss (x' - x) hg hb).trans hi⟩
  have he : y - x ∘ b.index = y - x' ∘ b.index + (x' - x) ∘ b.index := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, sub_add_sub_cancel]
  rw [he]
  exact (rms_add _ _).trans (add_le_add_right hf _)

end

end SectionConjecture.LogBound.Realization.Lifts
