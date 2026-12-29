import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth

/-!
# Radius and reciprocal estimates on the section

This file proves the radius, reciprocal, logarithm and polynomial estimates of C2.20
of the C2 curve construction on issue #2721, as specified in issue #3142.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Boundary

open OAI.AlgebraicGeometry.ZilberPink.Coefficients

/-- Radius in the section parameter, after restricting a localization to G = 0. -/
def faceRadius (n : ℕ) (a : ℕ → ℂ) : ℝ :=
  ‖a 0‖ / (4 * (1 + ∑ i ∈ Finset.range (n + 1), ‖a i‖))

namespace FaceRadius

/-- The constant coefficient makes the radius positive and at most one quarter. -/
theorem bounds (n : ℕ) (a : ℕ → ℂ) (hne : a 0 ≠ 0) :
    0 < faceRadius n a ∧ faceRadius n a ≤ 1 / 4 := by
  have hs : 0 ≤ ∑ i ∈ Finset.range (n + 1), ‖a i‖ :=
    Finset.sum_nonneg fun i _ ↦ norm_nonneg (a i)
  have ha : ‖a 0‖ ≤ ∑ i ∈ Finset.range (n + 1), ‖a i‖ :=
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (a i)) (by simp)
  have hd : 0 < 4 * (1 + ∑ i ∈ Finset.range (n + 1), ‖a i‖) := by positivity
  refine ⟨div_pos (norm_pos_iff.mpr hne) hd, ?_⟩
  rw [faceRadius, div_le_iff₀ hd]
  linarith

/-- On the double disk the tail has norm at most half the constant coefficient. -/
theorem polynomial_bound (n : ℕ) (a : ℕ → ℂ) (hne : a 0 ≠ 0)
    (w : ℂ) (hw : ‖w‖ ≤ 2 * faceRadius n a) :
    ‖a 0‖ / 2 ≤ ‖∑ i ∈ Finset.range (n + 1), a i * w ^ i‖ := by
  let s := (Finset.range (n + 1)).erase 0
  have hr := bounds n a hne
  have hw1 : ‖w‖ ≤ 1 := by linarith [hr.2]
  have hs : (∑ i ∈ s, ‖a i‖) ≤ ∑ i ∈ Finset.range (n + 1), ‖a i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun i _ _ ↦ norm_nonneg (a i))
  have hd : 0 < 4 * (1 + ∑ i ∈ Finset.range (n + 1), ‖a i‖) := by
    have := Finset.sum_nonneg (s := Finset.range (n + 1))
      (fun i _ ↦ norm_nonneg (a i))
    positivity
  have heq : faceRadius n a * (4 * (1 + ∑ i ∈ Finset.range (n + 1), ‖a i‖)) =
      ‖a 0‖ := div_mul_cancel₀ _ hd.ne'
  have htail : ‖∑ i ∈ s, a i * w ^ i‖ ≤ ‖a 0‖ / 2 := by
    calc
      ‖∑ i ∈ s, a i * w ^ i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖w‖ ^ i := by
        simpa only [norm_mul, norm_pow] using norm_sum_le s (fun i ↦ a i * w ^ i)
      _ ≤ ∑ i ∈ s, ‖a i‖ * (2 * faceRadius n a) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          ((pow_le_of_le_one (norm_nonneg w) hw1 (Finset.mem_erase.mp hi).1).trans hw)
          (norm_nonneg (a i))
      _ = (∑ i ∈ s, ‖a i‖) * (2 * faceRadius n a) := (Finset.sum_mul ..).symm
      _ ≤ (∑ i ∈ Finset.range (n + 1), ‖a i‖) * (2 * faceRadius n a) :=
        mul_le_mul_of_nonneg_right hs (by linarith [hr.1])
      _ ≤ ‖a 0‖ / 2 := by nlinarith [hr.1]
  have hsplit : a 0 + ∑ i ∈ s, a i * w ^ i =
      ∑ i ∈ Finset.range (n + 1), a i * w ^ i := by
    simpa only [pow_zero, mul_one] using
      Finset.add_sum_erase (Finset.range (n + 1)) (fun i ↦ a i * w ^ i) (a := 0) (by simp)
  have hnorm := norm_add_le (a 0 + ∑ i ∈ s, a i * w ^ i) (-(∑ i ∈ s, a i * w ^ i))
  simp only [add_neg_cancel_right, norm_neg] at hnorm
  rw [hsplit] at hnorm
  linarith

end FaceRadius

/-- The radius, its reciprocal and its logarithm have polynomial growth, and the
polynomial stays away from zero throughout the closed double disk (C2.20). -/
theorem radius_bounds {X : Type} (g : Growth X) (n : ℕ) (a : X → ℕ → ℂ)
    (h : ∀ i ≤ n, g.Bound (fun x => a x i))
    (hne : ∀ x, a x 0 ≠ 0) (hi : g.Bound (fun x => (a x 0)⁻¹)) :
    let r := fun x => faceRadius n (a x)
    (∀ x, 0 < r x ∧ r x ≤ 1/4) ∧
    g.Bound r ∧ g.Bound (fun x => (r x)⁻¹) ∧ g.Bound (fun x => Real.log (r x)) ∧
    ∀ x (w : ℂ), ‖w‖ ≤ 2 * r x →
      ‖a x 0‖ / 2 ≤ ‖∑ i ∈ Finset.range (n+1), a x i * w^i‖ := by
  dsimp only
  have hr (x : X) := FaceRadius.bounds n (a x) (hne x)
  have hs : g.Bound (fun x ↦ ∑ i ∈ Finset.range (n + 1), ‖a x i‖) := by
    apply Growth.sum
    intro i hi
    obtain ⟨k, hk⟩ := h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    exact ⟨k, by simpa only [norm_norm] using hk⟩
  have hi_norm : g.Bound (fun x ↦ ‖a x 0‖⁻¹) := by
    obtain ⟨k, hk⟩ := hi
    refine ⟨k, fun x ↦ ?_⟩
    simpa only [norm_inv, norm_norm] using hk x
  have hi_radius : g.Bound (fun x ↦ (faceRadius n (a x))⁻¹) := by
    have hb := ((Growth.const (g := g) (4 : ℝ)).mul
      ((Growth.const (g := g) (1 : ℝ)).add hs)).mul hi_norm
    apply hb.congr
    intro x
    rw [faceRadius, inv_div, div_eq_mul_inv]
  refine ⟨hr, Growth.bounded (c := (1 : ℝ) / 4) (fun x ↦ ?_), hi_radius, ?_, ?_⟩
  · rw [Real.norm_of_nonneg (hr x).1.le]
    exact (hr x).2
  · obtain ⟨k, hk⟩ := hi_radius
    refine ⟨k, fun x ↦ ?_⟩
    have hlog : Real.log (faceRadius n (a x)) ≤ 0 :=
      Real.log_nonpos (hr x).1.le (by linarith [(hr x).2])
    calc
      ‖Real.log (faceRadius n (a x))‖ = -Real.log (faceRadius n (a x)) :=
        Real.norm_of_nonpos hlog
      _ ≤ (faceRadius n (a x))⁻¹ := neg_le.mp (Real.neg_inv_le_log (hr x).1.le)
      _ ≤ g.base x ^ k := by
        simpa only [Real.norm_of_nonneg (inv_nonneg.mpr (hr x).1.le)] using hk x
  · intro x w hw
    exact FaceRadius.polynomial_bound n (a x) (hne x) w hw

end SectionConjecture.LogBound.PlaneAnchor.Boundary
