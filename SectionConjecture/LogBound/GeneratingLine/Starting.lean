import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Path
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap

import SectionConjecture.LogBound.GeneratingLine.Formula

/-! A rational starting map, uniform off the unit disk. -/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

/-- For large natural `M`, the factor `(1 - w²)/(1 + M w³)` preserves
the jet at zero while damping the entire affine line outside the unit disc. -/
private def damped (c v : ι → E) (M : ℕ) : Formula c v where
  D := 1 + C (M : E) * X ^ 3
  B := -(1 + C (M : E) * X)
  A i := (1 + C (M : E) * X) * (C (c i) - X * C (v i))
  at_zero := by simp
  at_one := by
    simp only [eval_add, eval_mul, eval_one, eval_C, eval_pow, eval_X, one_pow, mul_one]
    intro h
    have he := congrArg (algebraMap E ℂ) h
    rw [map_add, map_one, map_natCast, map_zero, add_comm, ← Nat.cast_succ] at he
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) he
  cancel := by simp
  aux i := by
    simp only [eval_mul, eval_C, eval_X, eval_add, eval_sub, eval_one, eval_pow, one_pow,
      mul_one, one_mul]
    exact mul_comm _ _

omit [Fintype ι] in
private theorem damped_eq (M : ℕ) (b : ι → ℂ) (w : ℂ)
    (hw : 1 + (M : ℂ) * w ^ 3 ≠ 0) :
    (damped c v M).atPoint b w - (algebraMap E ℂ ∘ c) =
      ((1 - w ^ 2) / (1 + (M : ℂ) * w ^ 3)) •
        (b + w • (algebraMap E ℂ ∘ v) - (algebraMap E ℂ ∘ c)) := by
  funext i
  simp only [Formula.atPoint, damped, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Function.comp_apply, smul_eq_mul, map_add, map_sub, map_neg, map_mul, map_pow,
    map_one, aeval_X, aeval_C, map_natCast]
  rw [div_mul_eq_mul_div, eq_div_iff hw, sub_mul, add_mul, div_mul_cancel₀ _ hw]
  ring

private theorem denom_le (M : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ((M : ℝ) - 1) * ‖w‖ ^ 3 ≤ ‖1 + (M : ℂ) * w ^ 3‖ := by
  rw [sub_mul, one_mul, add_comm]
  refine (sub_le_sub_left (one_le_pow₀ hw) _).trans ?_
  have h := norm_sub_le_norm_add ((M : ℂ) * w ^ 3) 1
  rw [Complex.norm_mul, Complex.norm_natCast, Complex.norm_pow, norm_one] at h
  exact h

/-- Uniform approximation of the constant auxiliary point on `‖w‖ ≥ 1`,
with the two prescribed Taylor coefficients at zero. -/
theorem exists_base (c v : ι → E) (K : Set (ι → ℂ)) (hK : IsCompact K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Formula c v, ∀ w : ℂ, 1 ≤ ‖w‖ → aeval w P.D ≠ 0 ∧
      ∀ b ∈ K, ‖P.atPoint b w - (algebraMap E ℂ ∘ c)‖ < δ := by
  obtain ⟨R, hR, hbnd⟩ := hK.isBounded.exists_pos_norm_le
  let v' := algebraMap E ℂ ∘ v
  let c' := algebraMap E ℂ ∘ c
  let L := R + ‖v'‖ + ‖c'‖
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * L / δ + 1)
  have hM' : 2 * L / δ < (M : ℝ) - 1 := lt_sub_iff_add_lt.mpr hM
  have hL : 0 < L := by unfold L; positivity
  have hp : 0 < (M : ℝ) - 1 := lt_trans (by positivity) hM'
  refine ⟨damped c v M, fun w hw => ?_⟩
  have hw' : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hD : 0 < ‖1 + (M : ℂ) * w ^ 3‖ :=
    lt_of_lt_of_le (by positivity) (denom_le M hw)
  refine ⟨?_, fun b hb => ?_⟩
  · simpa only [damped, map_add, map_one, map_mul, map_pow, aeval_C, aeval_X,
      map_natCast] using norm_pos_iff.mp hD
  have hA : ‖b + w • v' - c'‖ ≤ ‖w‖ * L := by
    calc
      _ ≤ ‖b‖ + ‖w‖ * ‖v'‖ + ‖c'‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        rw [← norm_smul]
        exact norm_add_le _ _
      _ ≤ ‖w‖ * L := by
        unfold L
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add ((hbnd b hb).trans (le_mul_of_one_le_left hR.le hw))
          le_rfl) (le_mul_of_one_le_left (norm_nonneg _) hw)
  have hW : ‖1 - w ^ 2‖ ≤ 2 * ‖w‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, two_mul]
    exact add_le_add (one_le_pow₀ hw) le_rfl
  rw [damped_eq M b w (norm_pos_iff.mp hD), norm_smul, norm_div, div_mul_eq_mul_div]
  apply (div_lt_iff₀ hD).mpr
  calc
    _ ≤ 2 * ‖w‖ ^ 2 * (‖w‖ * L) :=
      mul_le_mul hW hA (norm_nonneg _) (by positivity)
    _ = 2 * L * ‖w‖ ^ 3 := by ring
    _ < ((M : ℝ) - 1) * δ * ‖w‖ ^ 3 :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hM') (by positivity)
    _ = δ * (((M : ℝ) - 1) * ‖w‖ ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (denom_le M hw) hδ.le

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
