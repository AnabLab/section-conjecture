import SectionConjecture.LogBound.PlaneAnchor.Crossing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# A cylinder in a smooth nodal chart

The first coordinate rotates with the circle and the second against it.
The norm of the first coordinate determines the position along the cylinder
when the real part of the logarithmic increment is strictly negative.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open scoped unitInterval
open Set

private theorem continuous_rotated {X : Type*} [TopologicalSpace X]
    {a b L : X → ℂ} {t : X → I} {z : X → Circle}
    (ha : Continuous a) (hb : Continuous b) (hL : Continuous L)
    (ht : Continuous t) (hz : Continuous z) :
    Continuous (fun x => traverse (a x * (z x : ℂ)) (b x * (↑(z x)⁻¹ : ℂ)) (L x) (t x)) := by
  have hc : Continuous (fun u : Circle => (u : ℂ)) := continuous_subtype_val
  have hu : Continuous (fun x => (t x : ℝ)) := continuous_subtype_val.comp ht
  have hv := Complex.continuous_ofReal.comp hu
  exact ((ha.mul (hc.comp hz)).mul (hv.mul hL).cexp).prodMk
    ((hb.mul (hc.comp hz.inv)).mul ((continuous_const.sub hv).mul hL).cexp)

/-- The rotated family of logarithmic crossings. -/
def neck (a b L : ℂ) : C(I × Circle, ℂ × ℂ) where
  toFun x := traverse (a * (x.2 : ℂ)) (b * (↑x.2⁻¹ : ℂ)) L x.1
  continuous_toFun := continuous_rotated continuous_const continuous_const continuous_const
    continuous_fst continuous_snd

/-- Joint continuity when the endpoints and the logarithm vary. -/
theorem continuous_neck {X : Type*} [TopologicalSpace X] {a b L : X → ℂ}
    {t : X → I} {z : X → Circle}
    (ha : Continuous a) (hb : Continuous b) (hL : Continuous L)
    (ht : Continuous t) (hz : Continuous z) :
    Continuous (fun x => neck (a x) (b x) (L x) (t x, z x)) :=
  continuous_rotated ha hb hL ht hz

/-- Express the cylinder as the rotation of the original crossing. -/
theorem neck_rotated (a b L : ℂ) (t : I) (z : Circle) :
    neck a b L (t, z) =
      ((traverse a b L t).1 * (z : ℂ), (traverse a b L t).2 * (z : ℂ)⁻¹) := by
  simp [neck, traverse, mul_right_comm]

@[simp] theorem neck_start (a b L : ℂ) (z : Circle) :
    (neck a b L (0, z)).1 = a * (z : ℂ) := by
  simp [neck_rotated, traverse]

@[simp] theorem neck_finish (a b L : ℂ) (z : Circle) :
    (neck a b L (1, z)).2 = b * (↑z⁻¹ : ℂ) := by
  simp [neck_rotated, traverse]

theorem neck_norm_fst (a b L : ℂ) (t : I) (z : Circle) :
    ‖(neck a b L (t, z)).1‖ = ‖a‖ * Real.exp ((t : ℝ) * L.re) := by
  simp [neck_rotated, traverse, Complex.norm_exp]

/-- Distinct radii separate different times. At a fixed time the first coordinate
distinguishes the points of the circle. -/
theorem neck_injective {a L : ℂ} (b : ℂ) (ha : a ≠ 0) (hL : L.re < 0) :
    Function.Injective (neck a b L) := by
  rintro ⟨s, u⟩ ⟨t, v⟩ h
  have he := congrArg (fun w : ℂ × ℂ => ‖w.1‖) h
  simp only [neck_norm_fst] at he
  have hst : s = t := Subtype.ext (mul_right_cancel₀ hL.ne
    (Real.exp_injective (mul_left_cancel₀ (norm_ne_zero_iff.mpr ha) he)))
  subst t
  rw [neck_rotated, neck_rotated] at h
  have hn : (traverse a b L s).1 ≠ 0 := mul_ne_zero ha (Complex.exp_ne_zero _)
  exact Prod.ext rfl (Circle.ext (mul_left_cancel₀ hn (congrArg Prod.fst h)))

/-- Compactness gives a closed embedding into the chart. -/
theorem neck_closedEmbedding {a L : ℂ} (b : ℂ) (ha : a ≠ 0) (hL : L.re < 0) :
    Topology.IsClosedEmbedding (neck a b L) :=
  (neck a b L).continuous.isClosedEmbedding (neck_injective b ha hL)

/-- The phase factors cancel in the smoothing equation. -/
theorem neck_bounds (a b L : ℂ) (hL : L.re ≤ 0) (x : I × Circle) :
    let w := neck a b L x
    w.1 * w.2 = a * b * Complex.exp L ∧ ‖w.1‖ ≤ ‖a‖ ∧ ‖w.2‖ ≤ ‖b‖ := by
  obtain ⟨t, z⟩ := x
  have e : a * (z : ℂ) * (b * (↑z⁻¹ : ℂ)) = a * b := by
    rw [mul_mul_mul_comm, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one]
  have h := traverse_bounds (a * (z : ℂ)) (b * (↑z⁻¹ : ℂ)) L hL t.2
  rw [e, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one] at h
  exact h

/-- Every point of the smooth fibre in the closed box occurs on this cylinder. -/
theorem neck_range {a b L : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hL : L.re ≤ 0) :
    range (neck a b L) =
      {w | w.1 * w.2 = a * b * Complex.exp L ∧ ‖w.1‖ ≤ ‖a‖ ∧ ‖w.2‖ ≤ ‖b‖} := by
  refine Subset.antisymm (range_subset_iff.mpr (neck_bounds a b L hL)) ?_
  rintro w ⟨hw, h₁, h₂⟩
  have hn : w.1 ≠ 0 := left_ne_zero_of_mul (hw ▸ mul_ne_zero (mul_ne_zero ha hb)
    (Complex.exp_ne_zero L))
  let R := fun t : ℝ => ‖a * Complex.exp (t * L)‖
  have lo : R 1 ≤ ‖w.1‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hb)
    calc
      R 1 * ‖b‖ = ‖w.1 * w.2‖ := by
        simp only [R, hw, norm_mul, Complex.ofReal_one, one_mul]
        ring
      _ ≤ ‖w.1‖ * ‖b‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
  have hi : ‖w.1‖ ≤ R 0 := by simpa [R] using h₁
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    (show ContinuousOn R _ by unfold R; fun_prop) (show ‖w.1‖ ∈ Icc (R 1) (R 0) from ⟨lo, hi⟩)
  have hz : a * Complex.exp (t * L) ≠ 0 := mul_ne_zero ha (Complex.exp_ne_zero _)
  let z : Circle := ⟨w.1 / (a * Complex.exp (t * L)), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, ← he, div_self (norm_ne_zero_iff.mpr hz)])⟩
  let x : I × Circle := (⟨t, ht⟩, z)
  have hx : (neck a b L x).1 = w.1 := by
    rw [show x = (⟨t, ht⟩, z) from rfl, neck_rotated]
    exact mul_div_cancel₀ _ hz
  refine ⟨x, Prod.ext hx (mul_left_cancel₀ hn ?_)⟩
  exact (congrArg (· * (neck a b L x).2) hx.symm).trans ((neck_bounds a b L hL x).1.trans hw.symm)

end SectionConjecture.LogBound.PlaneAnchor.Node
