import SectionConjecture.LogBound.PointArc.Displacement

/-!
# The value of a truncated coordinate with an error slot

Trperiod 981–1009. The series has the prescribed value also
when the error or the time is zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointArc

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MarkedCharts
open scoped Classical

variable {I L K : Type} [Field K] [Fintype I] (c : ℕ → K) (ι : I ↪ L)
  (e : L → ℕ+) (t b : I) (n : ℕ)
variable [Fintype L] {W : Type} [NormedField W] (σ : K →+* W) (z : L → W)

/-- The truncation includes its constant term. -/
def partialSum (θ : W) : W :=
  ∑ m ∈ Finset.range (n + 1), σ (c m) * θ ^ m

omit [Fintype I] [Fintype L] in
theorem partialSum_eq (θ : W) :
    partialSum c n σ θ = σ (c 0) + partialSum (tail c) n σ θ := by
  simp only [partialSum, Finset.sum_range_succ', tail, Nat.succ_ne_zero,
    ite_false, ite_true, map_zero, pow_zero, mul_one, add_zero]
  rw [add_comm]

theorem absolute_change : Absolute σ z (change c ι e t b n) :=
  absolute_arc ι σ z t b _ _ n (tail c)

theorem absolute_relative : Absolute σ z (relative c ι e t b n) :=
  (absolute_C _).mul (absolute_change c ι e t b n σ z)

variable [CompleteSpace W] {θ err : W}
  (ht : z (ι t) ^ (e (ι t) : ℕ) = θ) (hb : z (ι b) ^ (e (ι b) : ℕ) = err)

include ht hb in
theorem eval_change :
    eval σ z (change c ι e t b n) = partialSum (tail c) n σ θ + err :=
  eval_arc ι σ z t b _ _ n (tail c) ht hb

include ht hb in
theorem eval_relative (hc : c 0 ≠ 0) :
    σ (c 0) * (1 + eval σ z (relative c ι e t b n)) = partialSum c n σ θ + err := by
  rw [relative, eval_mul (absolute_C _) (absolute_change c ι e t b n σ z), eval_C,
    eval_change c ι e t b n σ z ht hb, partialSum_eq c n σ θ, mul_add, mul_one,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, add_assoc]

include ht hb in
theorem eval_coordinate (hc : c 0 ≠ 0) :
    eval σ z (HahnSeries.C (c 0) * (1 + relative c ι e t b n)) =
      partialSum c n σ θ + err := by
  rw [factor c ι e t b n hc, eval_add (absolute_C _) (absolute_change c ι e t b n σ z),
    eval_C, eval_change c ι e t b n σ z ht hb, partialSum_eq c n σ θ, add_assoc]

end
end SectionConjecture.LogBound.PointArc
