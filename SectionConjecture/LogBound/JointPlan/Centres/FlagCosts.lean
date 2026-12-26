import SectionConjecture.LogBound.JointPlan.Centres.MatrixDisplay
import SectionConjecture.LogBound.Scales.Range

/-!
# From the two moving frames to ordinary entry costs

Trperiod 1160–1210, 1279–1308 and Proof-GridProfiles §§1–4. The
ambient rows and the basis columns may have different normalizations.
Changing them back costs a fixed power of the arithmetic size in
both directions. The active bound must still include the ramp inverse
and use the actual exponent at this index.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Filter
open scoped Matrix

namespace FlagMatrix

local instance : Digit := ⟨2, Nat.prime_two⟩

/-- The power of two multiplying an ordinary basis vector with marker
m. The index rounds down, including on the negative side. -/
def dyadic (k : ℕ) (m : ℝ) : ℂ :=
  (2 : ℂ) ^ Digit.index (-m * Real.log (k : ℝ))

/-- The dyadic change of basis is invertible at every index. -/
theorem dyadic_ne_zero (k : ℕ) (m : ℝ) : dyadic k m ≠ 0 :=
  zpow_ne_zero _ (by norm_num)

/-- At most one digit is lost by rounding the scale. This form also
works for a half-integral weight. -/
theorem log_dyadic (k : ℕ) (m : ℝ) :
    let t := -m * Real.log (k : ℝ)
    Real.log ‖dyadic k m‖ ≤ t ∧ t < Real.log ‖dyadic k m‖ + Real.log 2 := by
  have h : Real.log ‖dyadic k m‖ =
      (Digit.index (-m * Real.log (k : ℝ)) : ℝ) * Real.log 2 := by
    rw [dyadic, norm_zpow, Real.log_zpow]
    norm_num
  rw [h]
  exact ⟨Digit.index_lower _, Digit.index_upper _⟩

/-- Uniform bounds for the scale and its reciprocal. -/
theorem dyadic_bound {k P : ℕ} (hk : 2 ≤ k) {m : ℝ} (hm : |m| ≤ P) :
    ‖dyadic k m‖ ≤ (k : ℝ) ^ (P + 1) ∧ ‖(dyadic k m)⁻¹‖ ≤ (k : ℝ) ^ (P + 1) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have ha := Real.log_le_log (by norm_num) hk'
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ k by linarith)
  have hz := norm_pos_iff.mpr (dyadic_ne_zero k m)
  obtain ⟨h₁, h₂⟩ := log_dyadic k m
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  rw [norm_inv, ← Real.log_le_log_iff hz (by positivity),
    ← Real.log_le_log_iff (inv_pos.mpr hz) (by positivity), Real.log_inv, Real.log_pow]
  push_cast
  constructor <;> linarith [mul_le_mul_of_nonneg_right hm₁ hl,
    mul_le_mul_of_nonneg_right hm₂ hl]

variable {S : Shape} (U : FlagMatrix S)

/-- Write an ordinary frame in the moving coordinates of both bases.
The old basis vectors are multiplied by the row factors and the new
ones by the column factors. -/
def moving (k : ℕ) (μ ν : ListIndex S → ℝ) : Matrix (ListIndex S) (ListIndex S) ℂ :=
  Matrix.diagonal (fun i => (dyadic k (μ i))⁻¹) * U.mat * Matrix.diagonal (dyadic k ∘ ν)

private theorem inv_diag {J : Type} [DecidableEq J] [Fintype J]
    (v : J → ℂ) (hv : ∀ j, v j ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun j => (v j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  simp [hv, Matrix.diagonal_one]

/-- The inverse uses the opposite changes of coordinates, with the
markers on their original indices. -/
theorem moving_inv (k : ℕ) (μ ν : ListIndex S → ℝ) :
    (U.moving k μ ν)⁻¹ =
      Matrix.diagonal (fun i => (dyadic k (ν i))⁻¹) * U.mat⁻¹ * Matrix.diagonal (dyadic k ∘ μ) := by
  rw [moving, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    inv_diag (dyadic k ∘ ν) (fun i => dyadic_ne_zero k (ν i)),
    inv_diag (fun i => (dyadic k (μ i))⁻¹) (fun i => inv_ne_zero (dyadic_ne_zero k (μ i)))]
  simp only [Function.comp_def, inv_inv, Matrix.mul_assoc]

/-- Entry estimates on an ordinary basis and its inverse after
changing to moving coordinates. -/
def MovingBound (k : ℕ) (μ ν : ListIndex S → ℝ) (B : ℝ) : Prop :=
  ∀ i j, ‖U.moving k μ ν i j‖ ≤ B ∧ ‖(U.moving k μ ν)⁻¹ i j‖ ≤ B

private theorem scale_back {k P : ℕ} {x y : ℝ} {z : ℂ} {B : ℝ}
    (hk : 2 ≤ k) (hx : |x| ≤ P) (hy : |y| ≤ P)
    (hz : ‖(dyadic k x)⁻¹ * z * dyadic k y‖ ≤ B) :
    ‖z‖ ≤ (k : ℝ) ^ (2 * (P + 1)) * B := by
  have e : dyadic k x * ((dyadic k x)⁻¹ * z * dyadic k y) * (dyadic k y)⁻¹ = z := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (dyadic_ne_zero _ _), one_mul, mul_assoc,
      mul_inv_cancel₀ (dyadic_ne_zero _ _), mul_one]
  calc
    ‖z‖ = ‖dyadic k x‖ * ‖(dyadic k x)⁻¹ * z * dyadic k y‖ * ‖(dyadic k y)⁻¹‖ := by
      rw [← norm_mul, ← norm_mul, e]
    _ ≤ (k : ℝ) ^ (P + 1) * B * (k : ℝ) ^ (P + 1) :=
      mul_le_mul (mul_le_mul (dyadic_bound hk hx).1 hz (norm_nonneg _) (by positivity))
        (dyadic_bound hk hy).2 (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans hz))
    _ = _ := by rw [two_mul, pow_add]; ring

variable {U} {k P : ℕ} {μ ν : ListIndex S → ℝ} {B : ℝ}

/-- Two bounded marker vectors cost the same fixed power in both
directions. No dimension or condition number enters this change. -/
theorem MovingBound.cost_le (h : U.MovingBound k μ ν B) (hk : 2 ≤ k)
    (hμ : ∀ i, |μ i| ≤ P) (hν : ∀ i, |ν i| ≤ P) :
    U.cost ≤ (k : ℝ) ^ (2 * (P + 1)) * B := by
  apply (U.cost_le_iff _).mpr
  intro i j
  obtain ⟨h₁, h₂⟩ := h i j
  rw [U.moving_inv] at h₂
  simp only [moving, Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply] at h₁ h₂
  exact ⟨scale_back hk (hμ i) (hν j) h₁, scale_back hk (hν i) (hμ j) h₂⟩

/-- A fixed power of the arithmetic size can be paid at any retained
exponent. There is no passage to the limit of the exponents. -/
theorem pay_power {s C : ℝ} (hk : 2 ≤ k) (hs : 1 / 2 ≤ s) (n : ℕ) :
    (k : ℝ) ^ n * Real.exp (C * (k : ℝ) ^ s) ≤
      Real.exp ((C + 2 * n) * (k : ℝ) ^ s) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : (0 : ℝ) < k := by linarith
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ k by linarith)
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h₀ s)
  rw [Real.log_rpow h₀] at h
  have hlog : Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ s := by
    linarith [mul_le_mul_of_nonneg_right hs hl]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_exp]
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

/-- Active entries at the actual retained exponent.
The change to ordinary coordinates affects only the constant. -/
theorem MovingBound.active {C s : ℝ}
    (h : U.MovingBound k μ ν (Real.exp (C * (k : ℝ) ^ s)))
    (hk : 2 ≤ k) (hs : 1 / 2 ≤ s) (hμ : ∀ i, |μ i| ≤ P) (hν : ∀ i, |ν i| ≤ P) :
    U.cost ≤ Real.exp ((C + 2 * (↑(2 * (P + 1) : ℕ) : ℝ)) * (k : ℝ) ^ s) :=
  (h.cost_le hk hμ hν).trans (pay_power hk hs _)

/-- The ordinary dormant cost has a fixed polynomial bound.
For the subpower estimate in moving coordinates one can take n = 1
eventually. -/
theorem MovingBound.dormant {n : ℕ}
    (h : U.MovingBound k μ ν ((k : ℝ) ^ n))
    (hk : 2 ≤ k) (hμ : ∀ i, |μ i| ≤ P) (hν : ∀ i, |ν i| ≤ P) :
    U.cost ≤ (k : ℝ) ^ (2 * (P + 1) + n) := by
  rw [pow_add]
  exact h.cost_le hk hμ hν

end FlagMatrix
end
end SectionConjecture.LogBound.JointPlan.Centres
