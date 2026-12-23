import SectionConjecture.LogBound.MixedCoefficients.Data
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic

/-!
# Normal convergence inside the weighted polydisk

Theorem C.2 (`thm:many`). Clear the prescribed poles before
bounding the terms on a smaller closed polydisk.
-/

namespace SectionConjecture.LogBound.MixedCoefficients

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places PadicSchanuel
open scoped Classical

variable {m : ℕ}

/-- Theorem C.2 (`thm:many`), geometric decay after multiplication
by the monomial that clears the poles. For s < r the summands are
bounded by B times the product of (s/r)^(a i), since each weight
is at least one. Use `Exponential.Siegel.summable_fin_prod` and
the summability of the geometric series. -/
theorem normal {w : Fin m → ℕ} (hw : ∀ i, 0 < w i)
    {u : (Fin m → ℕ) → ℝ} (hu : ∀ a, 0 ≤ u a) {B s r : ℝ}
    (hs : 0 ≤ s) (hr : s < r) (hB : 0 ≤ B)
    (h : ∀ a, u a * r ^ degree w a ≤ B) :
    Summable (fun a => u a * s ^ degree w a) := by
  have hr0 : 0 < r := hs.trans_lt hr
  let q := s / r
  have hq0 : 0 ≤ q := div_nonneg hs hr0.le
  have hq1 : q < 1 := (div_lt_one hr0).mpr hr
  have hprod : Summable (fun a : Fin m → ℕ ↦ ∏ i, q ^ a i) :=
    Exponential.Siegel.summable_fin_prod (summable_geometric_of_lt_one hq0 hq1)
      (fun _ ↦ pow_nonneg hq0 _) m
  refine Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (hu a) (pow_nonneg hs _)) ?_
    (hprod.mul_left B)
  intro a
  have hdegree : (∑ i, a i) ≤ degree w a := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      a i = 1 * a i := (one_mul _).symm
      _ ≤ w i * a i := Nat.mul_le_mul_right _ (hw i)
  have heq : r * q = s := by
    change r * (s / r) = s
    rw [mul_comm, div_mul_cancel₀ _ hr0.ne']
  calc
    u a * s ^ degree w a = (u a * r ^ degree w a) * q ^ degree w a := by
      rw [mul_assoc, ← mul_pow, heq]
    _ ≤ B * q ^ degree w a := mul_le_mul_of_nonneg_right (h a) (pow_nonneg hq0 _)
    _ ≤ B * ∏ i, q ^ a i := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le hdegree) hB

end
end SectionConjecture.LogBound.MixedCoefficients
