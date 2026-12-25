import SectionConjecture.LogBound.TargetAccuracy.Payment

/-!
# From distance errors to errors in squared distance

Appendix A (`eq:realucal`). The calibration error is measured
in distance. A common second moment bound on the prescribed
measurements suffices to convert it to the budget for the
exact metric correction, with no factor from the list size.
-/

namespace SectionConjecture.LogBound.TargetAccuracy

noncomputable section
open Flags Volume OperandTests Construction
open OAI.NumberTheory.Transcendence.Schanuel
open CAT ShiftedLattice
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {n d : ℕ} {C : ComplexList d} {w : UnitAddTorus (Fin d)}
    {Q : Operands.{1} n} {σ β ρ : ℝ}

/-- Squared-length cost from two second moments. -/
theorem squares (x y : Fin n → ℝ) {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (hy : ∑ i, y i ^ 2 ≤ n * b ^ 2)
    (hx : ∑ i, (x i - y i) ^ 2 ≤ n * e ^ 2) :
    ∑ i, |x i ^ 2 - y i ^ 2| ≤ n * (e * (e + 2 * b)) := by
  have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |x i - y i|) (fun i => |y i|)
  simp only [sq_abs] at hh
  have h := hh.trans (mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hb, mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)] at h
  calc
    _ ≤ ∑ i, ((x i - y i) ^ 2 + 2 * (|x i - y i| * |y i|)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show x i ^ 2 - y i ^ 2 = (x i - y i) ^ 2 + 2 * ((x i - y i) * y i) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hx, h]

/-- Fix the numerical precision before choosing any finite representative. -/
theorem precision {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 < ρ) :
    ∃ e : ℝ, 0 < e ∧ e * (e + 2 * b) ≤ ρ ^ 2 := by
  let e := min 1 (ρ ^ 2 / (1 + 2 * b))
  have he : 0 < e := by unfold e; positivity
  refine ⟨e, he, ?_⟩
  have hl : e ≤ 1 := min_le_left _ _
  have hr : e ≤ ρ ^ 2 / (1 + 2 * b) := min_le_right _ _
  exact (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) he.le).trans
    ((le_div_iff₀ (by positivity)).mp hr)

end
end SectionConjecture.LogBound.TargetAccuracy
