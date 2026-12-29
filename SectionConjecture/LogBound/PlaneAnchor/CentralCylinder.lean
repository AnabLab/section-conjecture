import SectionConjecture.LogBound.PlaneAnchor.Crossing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-!
# The central cylinder at one node

Shrink each end circle radially to the node. The two ends use opposite
angular orientations. For nonzero radii the middle circle is the only
nontrivial fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open scoped unitInterval

/-- Parametrize the two closed discs on the central fibre of the node chart. -/
def cone (a b : ℂ) : C(I × Circle, ℂ × ℂ) where
  toFun x :=
    (a * (x.2 : ℂ) * ((max (1 - 2 * (x.1 : ℝ)) 0 : ℝ) : ℂ),
     b * (↑(x.2⁻¹) : ℂ) * ((max (2 * (x.1 : ℝ) - 1) 0 : ℝ) : ℂ))
  continuous_toFun := by
    have hz : Continuous (fun x : I × Circle => (x.2 : ℂ)) :=
      continuous_subtype_val.comp continuous_snd
    have hi : Continuous (fun x : I × Circle => (↑(x.2⁻¹) : ℂ)) :=
      continuous_subtype_val.comp (show Continuous (fun x : I × Circle => x.2⁻¹) from
        continuous_snd.inv)
    fun_prop

/-- At the initial end the first coordinate has the given angular parameter. -/
@[simp] theorem cone_zero (a b : ℂ) (z : Circle) :
    cone a b (0, z) = (a * z, 0) := by
  norm_num [cone]

/-- At the final end the second coordinate has the inverse angular parameter. -/
@[simp] theorem cone_one (a b : ℂ) (z : Circle) :
    cone a b (1, z) = (0, b * (↑(z⁻¹) : ℂ)) := by
  norm_num [cone]

/-- Every point of the middle circle goes to the node. -/
theorem cone_half (a b : ℂ) {x : I × Circle} (h : (x.1 : ℝ) = 1 / 2) :
    cone a b x = 0 := by
  apply Prod.ext <;> norm_num [cone, h]

private lemma cone_norms (a b : ℂ) (x : I × Circle) :
    ‖(cone a b x).1‖ = ‖a‖ * max (1 - 2 * (x.1 : ℝ)) 0 ∧
    ‖(cone a b x).2‖ = ‖b‖ * max (2 * (x.1 : ℝ) - 1) 0 := by
  simp only [cone, ContinuousMap.coe_mk, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _), and_self]

/-- With nonzero radii the parametrization identifies precisely the middle circle. -/
theorem cone_eq_iff {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {x y : I × Circle} :
    cone a b x = cone a b y ↔ x = y ∨ (x.1 : ℝ) = 1 / 2 ∧ (y.1 : ℝ) = 1 / 2 := by
  constructor
  · rintro he
    have hu := congrArg (fun w : ℂ × ℂ => ‖w.1‖) he
    have hv := congrArg (fun w : ℂ × ℂ => ‖w.2‖) he
    rw [(cone_norms a b x).1, (cone_norms a b y).1] at hu
    rw [(cone_norms a b x).2, (cone_norms a b y).2] at hv
    have hu' := mul_left_cancel₀ (norm_ne_zero_iff.mpr ha) hu
    have hv' := mul_left_cancel₀ (norm_ne_zero_iff.mpr hb) hv
    have ht : x.1 = y.1 := by
      have diff (s : ℝ) : max (1 - 2 * s) 0 - max (2 * s - 1) 0 = 1 - 2 * s := by
        rw [← neg_sub (1 : ℝ) (2 * s), max_zero_sub_max_neg_zero_eq_self]
      apply Subtype.ext
      have hd := diff (x.1 : ℝ)
      rw [hu', hv', diff] at hd
      linarith
    rcases lt_trichotomy (x.1 : ℝ) (1 / 2) with hl | hm | hr
    · left
      apply Prod.ext ht
      have hne : (↑(max (1 - 2 * (x.1 : ℝ)) 0) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (lt_max_of_lt_left (by linarith)).ne'
      have h := congrArg Prod.fst he
      dsimp only [cone, ContinuousMap.coe_mk] at h
      rw [← ht] at h
      exact Circle.ext (mul_left_cancel₀ ha (mul_right_cancel₀ hne h))
    · exact Or.inr ⟨hm, ht ▸ hm⟩
    · left
      apply Prod.ext ht
      have hne : (↑(max (2 * (x.1 : ℝ) - 1) 0) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (lt_max_of_lt_left (by linarith)).ne'
      have h := congrArg Prod.snd he
      dsimp only [cone, ContinuousMap.coe_mk] at h
      rw [← ht] at h
      exact inv_injective (Circle.ext (mul_left_cancel₀ hb (mul_right_cancel₀ hne h)))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [cone_half a b hx, cone_half a b hy]

/-- For nonzero radii the fibre over the node is exactly the middle circle. -/
theorem cone_eq_zero_iff {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {x : I × Circle} :
    cone a b x = 0 ↔ (x.1 : ℝ) = 1 / 2 := by
  let y : I × Circle := (⟨1 / 2, by constructor <;> norm_num⟩, 1)
  have hy : (y.1 : ℝ) = 1 / 2 := rfl
  rw [← cone_half a b hy, cone_eq_iff ha hb]
  exact ⟨fun h => h.elim (fun e => e ▸ hy) And.left, fun hx => Or.inr ⟨hx, hy⟩⟩

private lemma disc_polar {a w : ℂ} (hw : ‖w‖ ≤ ‖a‖) :
    ∃ (r : ℝ) (z : Circle), 0 ≤ r ∧ r ≤ 1 ∧ a * z * (r : ℂ) = w := by
  by_cases ha : a = 0
  · subst a
    have h : w = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hw) (norm_nonneg _))
    exact ⟨0, 1, le_rfl, zero_le_one, by simp [h]⟩
  refine ⟨‖w / a‖, Circle.exp (w / a).arg, norm_nonneg _, ?_, ?_⟩
  · rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr ha)).mpr hw
  · rw [Circle.coe_exp, mul_assoc, mul_comm (Complex.exp _),
      Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ ha]

/-- The image consists of both closed coordinate discs, also for zero radii. -/
theorem range_cone (a b : ℂ) :
    Set.range (cone a b) = {w | w.1 * w.2 = 0 ∧ ‖w.1‖ ≤ ‖a‖ ∧ ‖w.2‖ ≤ ‖b‖} := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [cone, ContinuousMap.coe_mk]
      rcases le_total (2 * (x.1 : ℝ)) 1 with h | h
      · simp [max_eq_right (sub_nonpos.mpr h)]
      · simp [max_eq_right (sub_nonpos.mpr h)]
    · rw [(cone_norms a b x).1]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (max_le (by linarith [x.1.2.1]) zero_le_one)
    · rw [(cone_norms a b x).2]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (max_le (by linarith [x.1.2.2]) zero_le_one)
  · rintro ⟨h, ha, hb⟩
    rcases mul_eq_zero.mp h with h₁ | h₂
    · obtain ⟨r, z, hr, hr', hz⟩ := disc_polar hb
      let t : I := ⟨(1 + r) / 2, by constructor <;> linarith⟩
      have hradius : 2 * (t : ℝ) - 1 = r := by dsimp [t]; ring
      have hzero : 1 - 2 * (t : ℝ) ≤ 0 := by linarith
      refine ⟨(t, z⁻¹), ?_⟩
      apply Prod.ext
      · simp [cone, h₁, max_eq_right hzero]
      · simpa only [cone, ContinuousMap.coe_mk, inv_inv, hradius, max_eq_left hr] using hz
    · obtain ⟨r, z, hr, hr', hz⟩ := disc_polar ha
      let t : I := ⟨(1 - r) / 2, by constructor <;> linarith⟩
      have hradius : 1 - 2 * (t : ℝ) = r := by dsimp [t]; ring
      have hzero : 2 * (t : ℝ) - 1 ≤ 0 := by linarith
      refine ⟨(t, z), ?_⟩
      apply Prod.ext
      · simpa only [cone, ContinuousMap.coe_mk, hradius, max_eq_left hr] using hz
      · simp [cone, h₂, max_eq_right hzero]

end SectionConjecture.LogBound.PlaneAnchor.Node
