import OAI.NumberTheory.Transcendence.Schanuel.Places.Height
import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.SmallDivisors

/-!
# The denominator of fractional Taylor powers

Proposition C.3 (`prop:height`), last paragraph. We use the
two binomial estimates of [S]. Only the nonarchimedean part of
the log denominator is charged, with product-formula mean log e.
-/

namespace SectionConjecture.LogBound.TaylorHeight

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places
open Real (exp log)

/-- Zero at infinity and minus the local log of e at finite places. -/
def loss (e : ℕ) (v : Place) : ℝ := v.a * log e - v.log e

/-- The archimedean cost of the binomial is handled separately. -/
theorem loss_arch (e : ℕ) (σ : Arch) : loss e (.arch σ) = 0 := by
  simp [loss, Place.log]

/-- At a finite place only the prime factors of e can contribute. -/
theorem loss_fin (e : ℕ) (v : FinitePlace) :
    loss e (.fin v) = -log (v.abv e) := by
  simp [loss, Place.log]

/-- Admissibility for every product-formula law of [S]. -/
theorem light_loss (e : ℕ) : Light (loss e) :=
  (LogBoundedOn.a.mul_const (log e)).sub (.log e)

/-- A variable root order contributes exactly log e globally. -/
theorem mean_loss (e : ℕ) (μ : Law) : μ.mean (loss e) = log e := by
  unfold loss
  rw [mean_sub, mean_mul_const, Law.mean_log, Law.mean_a, one_mul, sub_zero]

/-- The local loss is nonnegative. -/
theorem loss_nonneg (e : ℕ) [NeZero e] (v : Place) : 0 ≤ loss e v := by
  cases v with
  | arch σ => rw [loss_arch]
  | fin v =>
    rw [loss_fin]
    exact neg_nonneg.mpr (Real.log_nonpos (v.abv.nonneg _)
      (v.nonarch.apply_natCast_le_one (by simp) (map_one v.abv)))

/-- The real exponent on the mesh with denominator e. -/
def power (e : ℕ) (j : ℤ) : ℝ := (j : ℝ) / e

/-- Coefficient of the i-th Taylor term of the power with exponent j/e. -/
def binomial (e : ℕ) (j : ℤ) (i : ℕ) : ℂ :=
  ((Ring.choose ((j : ℚ) / e) i : ℚ) : ℂ)

/-- A single estimate at all places. In particular the term
involving the absolute exponent only occurs at infinity. -/
theorem binomial_le (e : ℕ) [NeZero e] (j : ℤ) (i : ℕ) (v : Place) :
    v.abv (binomial e j i) ≤ exp (v.a * (|power e j| + i) + 2 * i * loss e v) := by
  cases v with
  | arch σ =>
    simpa [binomial, Place.abv_arch, power, loss_arch, abs_div] using
      PadicSchanuel.Radicals.norm_choose (N := e) j i
  | fin v =>
    rw [loss_fin, Place.a_fin, zero_mul, zero_add, mul_neg, ← neg_mul, ← neg_mul]
    exact PadicSchanuel.Radicals.finite_choose (N := e) v.nonarch j i

end
end SectionConjecture.LogBound.TaylorHeight
