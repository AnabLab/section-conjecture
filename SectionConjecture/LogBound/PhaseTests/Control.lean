import SectionConjecture.LogBound.PhaseTests.Expression
import SectionConjecture.LogBound.PhaseTests.Recovery

/-!
# One continuous cost per complex comparison

§23.8, application of Lemma 23.2 to (21.4). The cost is normalized by
the desired endpoint accuracy. Markings and windows are averaged
before testing, so their number does not enter the list of failures.
-/

open Filter Topology MeasureTheory UnitAddTorus

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

namespace Windows

variable {d n : ℕ} (W : Windows d n)

/-- Input bounds for one complex comparison at fixed scale and replica.
For an already integrated boundary bound one may use a single leaf. -/
structure Budget where
  leaves : ℕ
  ε : ℝ
  nonneg : 0 ≤ ε
  tree : Expression (law d) ε (fun w => rms (W.boundary w)) leaves
  innerError : ℝ
  centreError : ℝ
  inner_nonneg : 0 ≤ innerError
  centre_nonneg : 0 ≤ centreError
  oscillation : ∀ j, (∫ w, meanSq (W.inner j w) ∂law d) ≤ innerError ^ 2
  close : ∀ j i, dist (W.centre j i) (W.target j i) ≤ centreError

variable {W} (B : W.Budget)

/-- Boundary, recovery and centre errors in (21.4). -/
def Budget.total := B.leaves * B.ε + B.innerError + B.centreError

/-- The normalized squared error, after averaging over the finite family. -/
def cost (W : Windows d n) (σ : ℝ) (w : UnitAddTorus (Fin d)) : ℝ :=
  meanSq (W.error w) / σ ^ 2

theorem continuous_cost (W : Windows d n) (σ : ℝ) : Continuous (W.cost σ) := by
  unfold cost meanSq
  apply Continuous.div_const
  refine continuous_finsetSum _ fun i _ => continuous_const.mul (Continuous.pow ?_ _)
  exact ((W.continuous_window _ _).comp (W.continuous_actual _)).dist continuous_const

theorem cost_nonneg (W : Windows d n) (σ : ℝ) (w) : 0 ≤ W.cost σ w :=
  div_nonneg (meanSq_nonneg _) (sq_nonneg _)

theorem Budget.integral (σ : ℝ) : (∫ w, W.cost σ w ∂law d) ≤ (B.total / σ) ^ 2 := by
  have ht := B.tree.estimate B.nonneg
  simp only [rms_sq] at ht
  unfold cost
  rw [integral_div, div_pow]
  exact div_le_div_of_nonneg_right
    (W.recovery (mul_nonneg (Nat.cast_nonneg _) B.nonneg) B.inner_nonneg B.centre_nonneg
      ht B.oscillation B.close) (sq_nonneg _)

theorem of_cost_lt {σ : ℝ} (hσ : 0 < σ) (w) (h : W.cost σ w < 1) :
    rms (W.error w) < σ := by
  rw [cost, div_lt_iff₀ (sq_pos_of_pos hσ), one_mul] at h
  exact (Real.sqrt_lt' hσ).mpr h

end Windows
end

end SectionConjecture.LogBound.Flags.PhaseTests
