import SectionConjecture.LogBound.PlaneAnchor.TreeWaist
import Mathlib.Data.Fintype.BigOperators

/-! # Radial extension of a chart and the signed tree-edge convention -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set Filter Topology OAI.NumberTheory.Transcendence Betti Analytic

/-- The standard meridian runs on the unit circle of the disk parameter. -/
lemma norm_positive (t : unitInterval) : ‖(positive t).val‖ = 1 := by
  change ‖fun _ : Fin 1 => (genLoop t : ℂ)‖ = 1
  rw [pi_norm_const, genLoop_apply, coe_cexp, Complex.norm_exp]
  simp [Complex.mul_re]

namespace Disk

variable {J : Type} [TopologicalSpace J] [Plots J] {S : Set J} {i : S}

private lemma scale_pos (z : Cn 1) : 0 < max 1 ‖z‖ :=
  zero_lt_one.trans_le (le_max_left _ _)

private def cap : C(Cn 1, Cn 1) where
  toFun z := (max 1 ‖z‖)⁻¹ • z
  continuous_toFun := ((continuous_const.max continuous_norm).inv₀
    fun z => (scale_pos z).ne').smul continuous_id

private lemma cap_le (z : Cn 1) : ‖cap z‖ ≤ 1 := by
  change ‖(max 1 ‖z‖)⁻¹ • z‖ ≤ 1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (scale_pos z).le, inv_mul_le_one₀ (scale_pos z)]
  exact le_max_right _ _

private lemma cap_eq {z : Cn 1} (h : ‖z‖ ≤ 1) : cap z = z := by
  change (max 1 ‖z‖)⁻¹ • z = z
  rw [max_eq_left h, inv_one, one_smul]

/-- Only the closed unit disk of the prescribed parametrization is used.
The holomorphic coordinate germ is unchanged by the extension. -/
def ofUnit (f : Cn 1 → J) (hc : ContinuousOn f {z | ‖z‖ ≤ 1}) (h0 : f 0 = i.val)
    (hn : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 → f z ∉ S) (ho : HolIsoAt f 0) : Disk i where
  chart := ⟨f ∘ cap, hc.comp_continuous cap.continuous cap_le⟩
  center := by change f (cap 0) = _; rw [cap_eq (z := 0) (by simp), h0]
  away := by
    intro z hz
    refine hn (cap z) ?_ (cap_le z)
    exact smul_ne_zero (inv_ne_zero (scale_pos z).ne') (show z ≠ 0 from hz)
  orient := by
    refine ho.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Cn 1) zero_lt_one] with z hz
    have h : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    change f z = f (cap z)
    rw [cap_eq h.le]

/-- Capping preserves all values in the closed disk. -/
lemma ofUnit_eq (f : Cn 1 → J) (hc : ContinuousOn f {z | ‖z‖ ≤ 1}) (h0 : f 0 = i.val)
    (hn : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 → f z ∉ S) (ho : HolIsoAt f 0)
    {z : Cn 1} (hz : ‖z‖ ≤ 1) : (ofUnit f hc h0 hn ho).chart z = f z :=
  congrArg f (cap_eq hz)

end Disk

/-- Split the positively oriented sum at the distinguished attachment.
The entries at self-nodes have zero coefficient. -/
lemma tree_reading {L G : Type} [Fintype L] [Fintype G] (join : G → Prop)
    [DecidablePred join] (label : Option {i // join i} ≃ L)
    (v : L → ℚ) (w : Option G → ℚ) (hv : ∑ j, v j = 0)
    (tree : v (label none) = w none)
    (link : ∀ i : {i // join i}, v (label (some i)) = w (some i.val)) :
    w none = -∑ i : G, ((if join i then 1 else 0 : ℤ) : ℚ) * w (some i) := by
  have h := (Fintype.sum_equiv label (fun j => v (label j)) v (fun _ => rfl)).trans hv
  rw [Fintype.sum_option, tree] at h
  simp_rw [link] at h
  apply eq_neg_of_add_eq_zero_left
  rw [← Fintype.sum_subtype_add_sum_subtype join]
  have h₁ (i : {i // join i}) : (if join i.val then 1 else 0 : ℤ) = 1 := ite_eq_left i.property
  have h₀ (i : {i // ¬ join i}) : (if join i.val then 1 else 0 : ℤ) = 0 := ite_eq_right i.property
  simpa only [h₁, h₀, Int.cast_one, Int.cast_zero, zero_mul, one_mul, Finset.sum_const_zero,
    add_zero] using h

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
