import SectionConjecture.LogBound.Flags.Windows

/-!
# From endpoint approximations to the comparison of means

In §23 (`sec:choose5`) the error for each operand is paid in root
mean square. An arithmetic comparison first concerns the averaged
squared distances. Even at H no signed error is truncated separately
in each coordinate.
-/

namespace SectionConjecture.LogBound.Flags

open Test

noncomputable section

variable {n : ℕ} {a b : Fin n → ℝ} {σ : ℝ} {j : Test} {w : Window n}

/-- Two endpoint estimates, with the pointwise triangle inequality. -/
structure Endpoints (a b : Fin n → ℝ) (σ : ℝ) : Prop where
  close : ∃ x y : Fin n → ℝ,
    (∀ i, |a i - b i| ≤ x i + y i) ∧ rms x ≤ σ ∧ rms y ≤ σ

/-- §23, replacing both operands. Bound the squared error by the
squared sum of endpoint errors before using `rms_add`. -/
theorem Endpoints.bound (e : Endpoints a b σ) : rms (a - b) ≤ 2 * σ := by
  obtain ⟨x, y, hxy, hx, hy⟩ := e.close
  calc
    rms (a - b) ≤ rms (x + y) := by
      apply Real.sqrt_le_sqrt
      unfold meanSq
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      obtain ⟨hl, hu⟩ := abs_le.mp (hxy i)
      exact sq_le_sq' hl hu
    _ ≤ rms x + rms y := rms_add x y
    _ ≤ σ + σ := add_le_add hx hy
    _ = 2 * σ := (two_mul σ).symm

/-- Estimates after the row integrations of §23, including the
one-sided estimate of §22 (`lem:fixed5`) only after taking the mean. -/
structure Window.Estimates (w : Window n) (j : Test) (σ : ℝ) : Prop where
  atFinite : Endpoints w.actual w.finiteApprox σ
  forward : j ≠ V → meanSq w.finiteApprox ≤ meanSq w.infiniteApprox + σ ^ 2
  reverse : j = V → meanSq w.infiniteApprox ≤ meanSq w.finiteApprox + σ ^ 2
  atInfinity : Endpoints w.infiniteApprox w.infinite σ
  realize : Endpoints w.infinite w.geometric σ

/-- §23, square root of the one-sided comparison. Bound the square
root of the sum by the sum of square roots separately in the two
directions, then use `Endpoints.bound` for the three replacements. -/
theorem Window.Estimates.bounds (e : w.Estimates j σ) (hσ : 0 ≤ σ) : w.Bounds j σ := by
  have compare {a b : Fin n → ℝ} (hab : meanSq a ≤ meanSq b + σ ^ 2) :
      rms a ≤ rms b + σ := by
    have hb : 0 ≤ rms b := Real.sqrt_nonneg _
    apply (Real.sqrt_le_left (add_nonneg hb hσ)).mpr
    rw [← rms_sq b] at hab
    exact hab.trans (pow_add_pow_le hb hσ two_ne_zero)
  exact ⟨e.atFinite.bound, fun hj => compare (e.forward hj),
    fun hj => compare (e.reverse hj), e.atInfinity.bound, e.realize.bound⟩

end
end SectionConjecture.LogBound.Flags
