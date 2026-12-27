import SectionConjecture.LogBound.PlaneAnchor.CylinderLabels
import SectionConjecture.LogBound.PlaneAnchor.PlacedInputs
import SectionConjecture.LogBound.PlaneAnchor.SwapChart

/-!
# Normalized coordinates on a closed cut

Use the same division by the branch radii for the exterior, the two
marked boundary families and both placed cylinders. On the upper branch
the circle label uses the inverse phase.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Set

/-- Scale both branch coordinates to unit radius. -/
def scaled (u v : ℂ) (z : ℂ × ℂ) : ℂ × ℂ := (z.1 / u, z.2 / v)

variable {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)

include hu hv in
/-- Scaling by nonzero cuts preserves both coordinates. -/
theorem scaled_injective : Function.Injective (scaled u v) := by
  intro a b h
  exact Prod.ext (div_left_inj' hu |>.mp (congrArg Prod.fst h))
    (div_left_inj' hv |>.mp (congrArg Prod.snd h))

include hu hv in
/-- Membership in the closed box is tested by the product norm. -/
theorem scaled_le (z : ℂ × ℂ) : ‖scaled u v z‖ ≤ 1 ↔ ‖z.1‖ ≤ ‖u‖ ∧ ‖z.2‖ ≤ ‖v‖ := by
  simp only [scaled, Prod.norm_def, max_le_iff, norm_div, div_le_one (norm_pos_iff.mpr hu),
    div_le_one (norm_pos_iff.mpr hv)]

include hu hv in
/-- The strict version describes exactly the open set to be deleted. -/
theorem scaled_lt (z : ℂ × ℂ) : ‖scaled u v z‖ < 1 ↔ ‖z.1‖ < ‖u‖ ∧ ‖z.2‖ < ‖v‖ := by
  simp only [scaled, Prod.norm_def, max_lt_iff, norm_div, div_lt_one (norm_pos_iff.mpr hu),
    div_lt_one (norm_pos_iff.mpr hv)]

namespace Chart

variable {S G : Type} {A : Chart S G} {F : Pencil S G} {y : S × G × ℂ}

/-- Reversing the branches also exchanges the cuts. -/
theorem swap_patch : A.swap.patch F y v u = A.patch F y u v := by
  ext x
  exact and_congr_right fun _ => and_congr_right fun _ => and_comm

/-- The upper label is the lower label in the exchanged chart. -/
theorem swap_lower (z : Circle) : A.swap.lower y v z⁻¹ = A.upper y v z := rfl

include hu hv in
/-- A normalized open box in the chart is exactly the strict patch. -/
theorem strictPatch_iff (z : F.fibre y) (hz : A.xy (y, A.uv (y, z.val)) = z.val) :
    z ∈ A.strictPatch F y u v ↔ ‖scaled u v (A.uv (y, z.val))‖ < 1 := by
  rw [scaled_lt hu hv]
  exact ⟨fun h => h.2, fun h => ⟨⟨z.property, hz, h.1.le, h.2.le⟩, h⟩⟩

variable [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {r : ℝ} (W : A.Window F y r) (bu : ‖u‖ ≤ r) (bv : ‖v‖ ≤ r)

include W in
/-- The exchanged axes give a window of the same size. -/
theorem Window.swap : A.swap.Window F y r := by
  have flip (z : ℂ × ℂ) (hz : ‖z‖ ≤ r) : ‖z.swap‖ ≤ r := by
    simpa only [Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm] using hz
  refine ⟨fun z hz => ?_, fun z hz => congrArg Prod.swap (W.right z.swap (flip z hz)), ?_⟩
  · let e := (ContinuousLinearMap.id ℂ (S × G × ℂ)).prodMap
      (ContinuousLinearEquiv.prodComm ℂ ℂ ℂ).toContinuousLinearMap
    exact (W.inverse z.swap (flip z hz)).comp (f := e) (e.analyticAt (y, z))
  · intro z hz
    exact (W.equation z.swap (flip z hz)).trans
      (congrArg (· - y.2.2 * A.h y) (mul_comm z.2 z.1))

include W hu bu bv in
/-- The lower boundary is in the closed patch and has the prescribed phase. -/
theorem Window.lower_label (small : ‖y.2.2 * A.h y‖ ≤ ‖u‖ * ‖v‖) (z : Circle) :
    A.lower y u z ∈ A.patch F y u v ∧
      (scaled u v (A.uv (y, A.lower y u z))).1 = (z : ℂ) := by
  let d := u * (z : ℂ)
  have dn : d ≠ 0 := mul_ne_zero hu z.coe_ne_zero
  have hd : ‖d‖ = ‖u‖ := by simp [d]
  let w := (d, y.2.2 * A.h y / d)
  have hw : ‖w.2‖ ≤ ‖v‖ := by
    rw [show w.2 = _ from rfl, norm_div, hd, div_le_iff₀ (norm_pos_iff.mpr hu), mul_comm ‖v‖]
    exact small
  have hb : ‖w‖ ≤ r := max_le (hd.le.trans bu) (hw.trans bv)
  change A.xy (y, w) ∈ A.patch F y u v ∧ (A.uv (y, A.xy (y, w))).1 / u = (z : ℂ)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [W.equation w hb]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ dn)
  · rw [W.right w hb]
  · rw [W.right w hb]; exact hd.le
  · rw [W.right w hb]; exact hw
  · rw [W.right w hb]
    exact mul_div_cancel_left₀ _ hu

include W hv bu bv in
/-- On the upper boundary the second coordinate traces the inverse circle. -/
theorem Window.upper_label (small : ‖y.2.2 * A.h y‖ ≤ ‖u‖ * ‖v‖) (z : Circle) :
    A.upper y v z ∈ A.patch F y u v ∧
      (scaled u v (A.uv (y, A.upper y v z))).2 = (↑(z⁻¹) : ℂ) := by
  have h := W.swap.lower_label hv bv bu (small.trans_eq (mul_comm _ _)) z⁻¹
  exact ⟨swap_patch ▸ h.1, h.2⟩

end Chart
end SectionConjecture.LogBound.PlaneAnchor.Node
