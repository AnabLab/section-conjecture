import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform control of lifted comb integrals

This file proves the uniform integral estimate in C2 step 9 of the plan on issue #2721,
as stated in issue #3150.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

/-- Uniform cost of an adjoint differential on a lifted straight segment.
Polynomial terms are indexed by J with fixed exponent pairs. -/
theorem leg_integral {T J : Type} [Fintype J]
    (base : T → ℝ) (htwo : ∀ t, 2 ≤ base t) (a : J → T → ℂ) (d e : J → ℕ)
    (x y fy : T → ℝ → ℂ) (v : T → ℂ)
    (ha : ∀ j, ∃ k : ℕ, ∀ t, ‖a j t‖ ≤ base t ^ k)
    (hv : ∃ k : ℕ, ∀ t, ‖v t‖ ≤ base t ^ k)
    (h : ∃ k : ℕ, ∀ t, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖x t u‖ ≤ base t ^ k ∧ ‖y t u‖ ≤ base t ^ k ∧
      ‖(fy t u)⁻¹‖ ≤ base t ^ k)
    (cont : ∀ t, ContinuousOn (x t) (Set.Icc 0 1) ∧
      ContinuousOn (y t) (Set.Icc 0 1) ∧ ContinuousOn (fy t) (Set.Icc 0 1))
    (hne : ∀ t, ∀ u ∈ Set.Icc (0 : ℝ) 1, fy t u ≠ 0) :
    ∃ k : ℕ, ∀ t, ‖∫ u in (0 : ℝ)..1,
      (∑ j, a j t * x t u ^ d j * y t u ^ e j) * v t / fy t u‖ ≤ base t ^ k := by
  classical
  let ka : J → ℕ := fun j ↦ (ha j).choose
  have hka (j : J) (t : T) : ‖a j t‖ ≤ base t ^ ka j := (ha j).choose_spec t
  obtain ⟨kv, hv⟩ := hv
  obtain ⟨kxy, hxy⟩ := h
  let n : J → ℕ := fun j ↦ ka j + kxy * d j + kxy * e j
  let N : ℕ := ∑ j, n j
  refine ⟨Fintype.card J + N + kv + kxy, fun t ↦ ?_⟩
  have hb1 : 1 ≤ base t := le_trans one_le_two (htwo t)
  have hb0 : 0 ≤ base t := le_trans zero_le_one hb1
  have hc : (Fintype.card J : ℝ) ≤ base t ^ Fintype.card J := by
    calc
      (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ Fintype.card J := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ)).2 (Nat.le_of_lt (Nat.lt_two_pow_self))
      _ ≤ base t ^ Fintype.card J := pow_le_pow_left₀ (by norm_num) (htwo t) _
  have hbound (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ‖(∑ j, a j t * x t u ^ d j * y t u ^ e j) * v t / fy t u‖ ≤
        base t ^ (Fintype.card J + N + kv + kxy) := by
    obtain ⟨hx, hy, hfy⟩ := hxy t u hu
    have hterm (j : J) : ‖a j t * x t u ^ d j * y t u ^ e j‖ ≤ base t ^ N := by
      calc
        ‖a j t * x t u ^ d j * y t u ^ e j‖ =
            ‖a j t‖ * ‖x t u‖ ^ d j * ‖y t u‖ ^ e j := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
        _ ≤ base t ^ ka j * (base t ^ kxy) ^ d j * (base t ^ kxy) ^ e j :=
          mul_le_mul
            (mul_le_mul (hka j t) (pow_le_pow_left₀ (norm_nonneg _) hx _)
              (pow_nonneg (norm_nonneg _) _) (pow_nonneg hb0 _))
            (pow_le_pow_left₀ (norm_nonneg _) hy _)
            (pow_nonneg (norm_nonneg _) _)
            (mul_nonneg (pow_nonneg hb0 _) (pow_nonneg (pow_nonneg hb0 _) _))
        _ = base t ^ n j := by simp only [n, pow_add, pow_mul]
        _ ≤ base t ^ N :=
          pow_le_pow_right₀ hb1
            (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (Finset.mem_univ j))
    have hsum : ‖∑ j, a j t * x t u ^ d j * y t u ^ e j‖ ≤
        base t ^ (Fintype.card J + N) := by
      calc
        ‖∑ j, a j t * x t u ^ d j * y t u ^ e j‖ ≤
            ∑ j, ‖a j t * x t u ^ d j * y t u ^ e j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : J, base t ^ N := Finset.sum_le_sum (fun j _ ↦ hterm j)
        _ = (Fintype.card J : ℝ) * base t ^ N := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ base t ^ Fintype.card J * base t ^ N :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hb0 _)
        _ = base t ^ (Fintype.card J + N) := (pow_add _ _ _).symm
    calc
      ‖(∑ j, a j t * x t u ^ d j * y t u ^ e j) * v t / fy t u‖ =
          ‖∑ j, a j t * x t u ^ d j * y t u ^ e j‖ * ‖v t‖ * ‖(fy t u)⁻¹‖ := by
        rw [div_eq_mul_inv, norm_mul, norm_mul]
      _ ≤ base t ^ (Fintype.card J + N) * base t ^ kv * base t ^ kxy :=
        mul_le_mul
          (mul_le_mul hsum (hv t) (norm_nonneg _) (pow_nonneg hb0 _)) hfy
          (norm_nonneg _) (mul_nonneg (pow_nonneg hb0 _) (pow_nonneg hb0 _))
      _ = base t ^ (Fintype.card J + N + kv + kxy) := by
        simp only [pow_add]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (fun u hu ↦ hbound u (Set.Ioc_subset_Icc_self
      (by simpa only [Set.uIoc_of_le zero_le_one] using hu)))
  simpa only [sub_zero, abs_one, mul_one] using hi

end SectionConjecture.LogBound.PlaneAnchor.Comb
