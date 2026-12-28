import SectionConjecture.LogBound.Coding.PhysicalPolylogTail
import SectionConjecture.LogBound.Coding.BandCode

/-!
# Size of a lift before setting the positive truncation order

At cutoff zero the finite sum vanishes. Its tail is the entire lift,
so the coefficient estimate with that cutoff charges the first power
of the monomial. The actual degree and mass costs are polynomial in
the scale. Uniformly on the admitted band the first power pays them.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.OutputJets

open OAI.NumberTheory.Transcendence MvPolynomial PolyAction
open PadicSchanuel Encoding Polylogarithm Filter Real Scales
open scoped MvPolynomialNorm

@[simp] theorem physicalCut_zero {Q : Type} (u : Q) (r : ℕ)
    (w : MonomialWeights Q) (q : Q → ℂ) : physicalCut u r 0 w q = 0 := by
  have empty : Finset.Icc 1 (0 : ℕ) = ∅ := by
    ext n
    simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
    omega
  simp [physicalCut, physicalSeries, truncatedPolylogFactor, liCut, empty]

/-- First-power estimate on every physical register, including the
empty support. The point only enters through its evaluated monomials. -/
theorem physicalLift_small {Q : Type} (u : Q) (r : ℕ) (w : MonomialWeights Q) (Y : Q → ℂ)
    {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ) (half : δ ≤ 1/2)
    (degree : ∀ m ∈ w.support, (m.degree : ℝ) ≤ W)
    (small : ∀ m ∈ w.support, ‖monoEval m (spin ∘ Y)‖ ≤ δ) :
    ‖lift r w Y‖ ≤ ‖w‖ * (physicalTailCost r W * δ) := by
  have tail := physicalCut_error u r 0 w (spin ∘ Y) hW hδ degree
    (fun m hm => (small m hm).trans half)
    (fun m hm => by simpa only [Nat.zero_div, zero_add, pow_one] using small m hm)
  rw [physicalCut_zero, sub_zero] at tail
  exact tail

/-- The threshold depends on the polynomial exponent, before either
of the exponents of the retained pair is selected. -/
theorem eventually_lift_small (B : Band) (N : ℕ) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s → k ^ N * Encoding.decay k s 0 ≤ 1 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 10)).const_mul_left
    (2 * (N : ℝ))
  filter_upwards [h.bound one_pos, eventually_ge_atTop (1 : ℝ)] with k h hk
  intro α s adm
  have pos := zero_lt_one.trans_le hk
  have step : 2 * (N : ℝ) * log k ≤ k ^ (7 / 10 : ℝ) := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos pos _), one_mul] using h
  have bound := step.trans (rpow_le_rpow_of_exponent_le hk (B.admitted_common adm).floor.le)
  rw [← exp_log (pow_pos pos N), log_pow, Encoding.decay, Nat.cast_zero, zero_add, mul_one,
    ← exp_add, exp_le_one_iff]
  linarith only [bound]

end SectionConjecture.LogBound.Coding.OutputJets
