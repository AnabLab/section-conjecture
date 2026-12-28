import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolylogTruncation
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagNormBounds

/-!
# Polylogarithm tails after identifying the physical output slots

The ramp is now a specified physical slot. The other letters may
have been specialized to one or identified before collecting terms.
The estimate takes the degree of each collected monomial directly.
It adapts the `lift_error` estimate of openai/math at
`25d68c071b4859f800ddbe07a3d51f37830104d2`, in
`OAI/NumberTheory/Transcendence/PadicSchanuel/Encoding/PolylogTruncation.lean`,
using `factor_error` for each retained logarithmic degree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.OutputJets

open OAI.Algebra OAI.NumberTheory.Transcendence MvPolynomial PolyAction
open PadicSchanuel Encoding Polylogarithm
open scoped MvPolynomialNorm

variable {Q : Type} (u : Q) (r K : ℕ)

/-- The logarithmic jet of one monomial, cut at its allowed ramp degree. -/
def physicalSeries (m : Q →₀ ℕ) (q : Q → ℂ) : MvPolynomial Q ℂ :=
  ∑ j ∈ Finset.range r,
    C (truncatedPolylogFactor r j (K / m u) (monoEval m q)) * dot m X ^ j

/-- Add the truncated jets after collecting weights in the physical slots. -/
def physicalCut (w : MonomialWeights Q) (q : Q → ℂ) : MvPolynomial Q ℂ :=
  ∑ m ∈ w.support, C (↑(w.coeff m) : ℂ) * physicalSeries u r K m q

/-- Factor multiplying the pointwise tail bound at order r and degree bound W. -/
def physicalTailCost (r : ℕ) (W : ℝ) : ℝ :=
  r * ((r - 1).factorial * 2) * (1 + W) ^ r

/-- Bound the total coefficient norm using a common tail bound on the support. -/
theorem physicalCut_error (w : MonomialWeights Q) (q : Q → ℂ)
    {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hw : ∀ m ∈ w.support, (m.degree : ℝ) ≤ W)
    (hz : ∀ m ∈ w.support, ‖monoEval m q‖ ≤ 1/2)
    (hp : ∀ m ∈ w.support, ‖monoEval m q‖ ^ (K / m u + 1) ≤ δ) :
    ‖qLift r w q - physicalCut u r K w q‖ ≤ ‖w‖ * (physicalTailCost r W * δ) := by
  rw [qLift, physicalCut, ← Finset.sum_sub_distrib, MvPolynomial.norm_eq_sum w, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [← mul_sub]
  refine norm_mul_le_of_le (by rw [norm_C]; simp [Int.norm_eq_abs]) ?_
  rw [physicalSeries, ← Finset.sum_sub_distrib, physicalTailCost,
    mul_right_comm _ (_ ^ r) δ, mul_assoc (r : ℝ), mul_assoc (r : ℝ)]
  refine norm_sum_le_card_mul (by rw [Finset.card_range]) (by positivity) fun j hj => ?_
  rw [← sub_mul, ← map_sub, mul_assoc _ 2 δ]
  refine norm_mul_le_of_le (by rw [norm_C]; exact factor_error _ _ _ (hz m hm) (hp m hm)) ?_
  refine norm_pow_le_of_le ?_ (le_add_of_nonneg_right hW) (Finset.mem_range.mp hj).le
  apply (norm_dot_le m (fun i => (norm_X i).le)).trans
  rw [mul_one]
  exact (hw m hm).trans (le_add_of_nonneg_left zero_le_one)

/-- The same bound for any one coefficient at a logarithm of the physical point. -/
theorem physicalCut_coeff (w : MonomialWeights Q) (q : Q → ℂ) (Y : Q → ℂ)
    (hy : spin ∘ Y = q) {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hw : ∀ m ∈ w.support, (m.degree : ℝ) ≤ W)
    (hz : ∀ m ∈ w.support, ‖monoEval m q‖ ≤ 1/2)
    (hp : ∀ m ∈ w.support, ‖monoEval m q‖ ^ (K / m u + 1) ≤ δ) (l : Q →₀ ℕ) :
    ‖coeff l (lift r w Y) - coeff l (physicalCut u r K w q)‖ ≤
      ‖w‖ * (physicalTailCost r W * δ) := by
  rw [lift, hy, ← coeff_sub]
  exact (norm_coeff_le _ _).trans (physicalCut_error u r K w q hW hδ hw hz hp)

end SectionConjecture.LogBound.Coding.OutputJets
