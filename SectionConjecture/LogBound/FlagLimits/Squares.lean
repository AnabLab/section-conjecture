import SectionConjecture.LogBound.FlagLimits.Profile

/-!
# Two linear measurements of each flag

Section 15 (`sec:metric`) and Theorem 19.1 (`thm:pair5`).
Keep the anchor squared and take the square root of the second
measurement only after averaging.
-/

namespace SectionConjecture.LogBound.FlagLimits

noncomputable section

/-- The two coordinates before the square root in a reading. -/
inductive Part
  | anchor
  | distance
  deriving DecidableEq

instance : Fintype Part :=
  ⟨{.anchor, .distance}, by intro j; cases j <;> simp⟩

/-- Squared distance from the anchor or from the measured point. -/
def square (b t : ℕ) (z : Profile) : Part → ℝ
  | .anchor => (t : ℝ) ^ 2 * speed b z
  | .distance => (t : ℝ) ^ 2 * speed b z - z (.signal t)

theorem anchor_eq (b t : ℕ) (z : Profile) :
    (reading b z t).anchorSq = square b t z .anchor := rfl

theorem rms_eq (b t : ℕ) (z : Profile) :
    (reading b z t).rms = Real.sqrt (square b t z .distance) := rfl

/-- Validity identifies the second coordinate with the actual square. -/
theorem Valid.distance_eq {b : ℕ} {C : ℝ} {z : Profile} (h : Valid b C z) (t : ℕ) :
    FlagLimits.square b t z .distance = (reading b z t).rms ^ 2 :=
  (h.square t).symm

variable {ι : Type*} [Fintype ι] (b t : ℕ) (w : ι → ℝ) (z : ι → Profile)

theorem speed_sum :
    speed b (∑ i, w i • z i) = ∑ i, w i * speed b (z i) := by
  simp only [speed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- One probability vector works at both coordinates and every time. -/
theorem square_sum (j : Part) :
    square b t (∑ i, w i • z i) j = ∑ i, w i * square b t (z i) j := by
  cases j <;> simp only [square, speed_sum, Finset.mul_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm ((t : ℝ) ^ 2)]

end
end SectionConjecture.LogBound.FlagLimits
