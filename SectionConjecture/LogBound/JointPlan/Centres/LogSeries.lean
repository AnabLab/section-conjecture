import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Log
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp

/-!
# Inverse exponential and logarithmic jets

The unscaled changes of displacement used in §17.3 (`trrank.tex`, lines 185–227)
are the mutually inverse formal series `exp X - 1` and `log(1 + X)`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The truncation of `exp X - 1` through degree `n`, evaluated at `x`. -/
def jetExp (n : ℕ) (x : A) : A :=
  Polynomial.aeval x (PowerSeries.trunc (n + 1) (PowerSeries.exp ℂ - 1))

/-- The truncation of `log(1 + X)` through degree `n`, evaluated at `x`. -/
def jetLog (n : ℕ) (x : A) : A :=
  Polynomial.aeval x (PowerSeries.trunc (n + 1) (PowerSeries.log ℂ))

private theorem pow_aeval_trunc_eq_zero {n : ℕ} {x : A} (hx : x ^ (n + 1) = 0)
    (f : PowerSeries ℂ) (hf : f.constantCoeff = 0) :
    Polynomial.aeval x (PowerSeries.trunc (n + 1) f) ^ (n + 1) = 0 := by
  obtain ⟨p, hp⟩ := Polynomial.X_dvd_iff.mpr (show (PowerSeries.trunc (n + 1) f).coeff 0 = 0 by
    simp [PowerSeries.coeff_trunc, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf])
  rw [hp, map_mul, Polynomial.aeval_X, mul_pow, hx, zero_mul]

section

open OAI.NumberTheory.Transcendence.Groups

local instance : Algebra ℚ A := ((algebraMap ℂ A).comp (algebraMap ℚ ℂ)).toAlgebra

private theorem jetExp_eq_exp_sub_one {n : ℕ} {x : A} (hx : x ^ (n + 1) = 0) :
    jetExp n x = IsNilpotent.exp x - 1 := by
  rw [jetExp, PowerSeries.trunc_sub, PowerSeries.trunc_one, map_sub, map_one,
    Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, IsNilpotent.exp_eq_sum hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [PowerSeries.coeff_exp, RingHom.map_rat_algebraMap, Algebra.smul_def, one_div]

private theorem jetLog_eq_logOnePlus {n : ℕ} {x : A} (hx : x ^ (n + 1) = 0) :
    jetLog n x = NilSeries.logOnePlus x := by
  rw [jetLog, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range,
    NilSeries.logOnePlus_eq_sum hx]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp [hi]
  · simp only [PowerSeries.coeff_log, ite_eq_right hi, RingHom.map_rat_algebraMap, Algebra.smul_def]

/-- Applying the exponential jet to the logarithmic displacement recovers `x`
(`trrank.tex`, lines 220–227). -/
theorem jetExp_jetLog {n : ℕ} {x : A} (hx : x ^ (n + 1) = 0) :
    jetExp n (jetLog n x) = x := by
  have hy : jetLog n x ^ (n + 1) = 0 :=
    pow_aeval_trunc_eq_zero hx (PowerSeries.log ℂ) PowerSeries.constantCoeff_log
  rw [jetExp_eq_exp_sub_one hy, jetLog_eq_logOnePlus hx,
    NilSeries.exp_logOnePlus ⟨_, hx⟩, add_sub_cancel_right]

/-- Applying the logarithmic jet to the exponential displacement recovers `x`
(`trrank.tex`, lines 220–227). -/
theorem jetLog_jetExp {n : ℕ} {x : A} (hx : x ^ (n + 1) = 0) :
    jetLog n (jetExp n x) = x := by
  have hy : jetExp n x ^ (n + 1) = 0 :=
    pow_aeval_trunc_eq_zero hx (PowerSeries.exp ℂ - 1) (by simp)
  rw [jetLog_eq_logOnePlus hy, jetExp_eq_exp_sub_one hx]
  exact NilSeries.logOnePlus_exp_sub_one ⟨_, hx⟩

end
end
end SectionConjecture.LogBound.JointPlan.Centres
