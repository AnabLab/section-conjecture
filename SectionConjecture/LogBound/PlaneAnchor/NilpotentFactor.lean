import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The nilpotent factor from one turn of the periods

The affine expression in the logarithm and the actual monodromy determine the
coefficient of the logarithm. The resulting factorization works on every sheet
over a single neighbourhood of the limiting fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A single turn identifies the logarithmic coefficient, even for singular periods. -/
theorem factor_of_turn {N U B P₀ P₁ : Matrix n n ℂ} {τ : ℂ} (hN : N * N = 0)
    (h₀ : P₀ = U + τ • B) (h₁ : P₁ = U + (τ + 1) • B)
    (turn : P₁ = (1 + N) * P₀) :
    B = N * U ∧ P₀ = (1 + τ • N) * U := by
  have step : P₁ = P₀ + B := by rw [h₁, h₀, add_smul, one_smul, add_assoc]
  have hB : B = N * P₀ := by
    rw [step, Matrix.add_mul, Matrix.one_mul] at turn
    exact add_left_cancel turn
  have hNB : N * B = 0 := by rw [hB, ← Matrix.mul_assoc, hN, Matrix.zero_mul]
  have hU : B = N * U := by
    calc
      B = N * P₀ := hB
      _ = N * U := by rw [h₀, Matrix.mul_add, Matrix.mul_smul, hNB, smul_zero, add_zero]
  exact ⟨hU, by rw [h₀, hU, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]⟩

/-- Invertibility of the regular part at the centre suffices for all nearby sheets. -/
theorem eventually_factor_of_turn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {N : Matrix n n ℂ} {U B : X → Matrix n n ℂ}
    {P : X → ℂ → Matrix n n ℂ} (hN : N * N = 0)
    (ha : ∀ i j, AnalyticAt ℂ (fun y => U y i j) x) (hx : IsUnit (U x))
    (h : ∀ᶠ y in 𝓝 x, ∀ τ : ℂ, Complex.exp (2 * Real.pi * Complex.I * τ) = w y →
      P y τ = U y + τ • B y ∧ P y (τ + 1) = (1 + N) * P y τ) :
    ∀ᶠ y in 𝓝 x, IsUnit (U y) ∧ ∀ τ : ℂ, Complex.exp (2 * Real.pi * Complex.I * τ) = w y →
      P y τ = (1 + τ • N) * U y ∧ IsUnit (P y τ) := by
  have hc : ContinuousAt U x := by
    change ContinuousAt (fun y i j => U y i j) x
    exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (ha i j).continuousAt
  have hd : Continuous (Matrix.det : Matrix n n ℂ → ℂ) := continuous_id.matrix_det
  have hu : ∀ᶠ y in 𝓝 x, (U y).det ≠ 0 :=
    (hd.continuousAt.comp hc).eventually (eventually_ne_nhds
      ((U x).isUnit_iff_isUnit_det.mp hx).ne_zero)
  filter_upwards [hu, h] with y hy hP
  have hunit := (U y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hy)
  refine ⟨hunit, fun τ hτ => ?_⟩
  have hτ' : Complex.exp (2 * Real.pi * Complex.I * (τ + 1)) = w y := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hτ]
  obtain ⟨h₀, turn⟩ := hP τ hτ
  have hf := (factor_of_turn hN h₀ (hP (τ + 1) hτ').1 turn).2
  have hnil : IsNilpotent (τ • N) :=
    ⟨2, by rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, hN, smul_zero, smul_zero]⟩
  refine ⟨hf, ?_⟩
  rw [hf]
  exact hnil.isUnit_one_add.mul hunit

end SectionConjecture.LogBound.PlaneAnchor
