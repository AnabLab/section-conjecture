import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Lemmas

/-!
# A rational comparison near a marking

This file proves that two markings are compared by one rational matrix near a point,
as required by C2.13 of the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Matrix Filter Topology

/-- In a neighbourhood of one mark the rational comparison with a fixed
continuous patch is constant. This is a statement on the marking space,
before pulling back by a plot that need only be continuous at zero. -/
theorem rational_germ {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {n : Type} [Fintype n] [DecidableEq n]
    (U : X → GL n ℂ) (hU : Continuous (fun y => (U y).val))
    {x : X} (V : X → Matrix n n ℂ)
    (near : ∀ᶠ y in 𝓝 x, ContinuousAt V y ∧
      ∃ g : GL n ℚ, V y = g.val.map (algebraMap ℚ ℂ) * (U y).val) :
    ∃ g : GL n ℚ, ∀ᶠ y in 𝓝 x, (U y).val = g.val.map (algebraMap ℚ ℂ) * V y := by
  obtain ⟨W, ⟨hW, hWpath⟩, hnear⟩ := (path_connected_basis x).mem_iff.mp near
  have hxW : x ∈ W := mem_of_mem_nhds hW
  have hUi : Continuous (fun y ↦ ((U y)⁻¹).val) := by
    simp only [GeneralLinearGroup.coe_inv]
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    apply (continuousAt_matrix_inv (U y).val ?_).comp
      (f := fun z ↦ (U z).val) hU.continuousAt
    simpa only [Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ (GeneralLinearGroup.det_ne_zero (U y)))
  let R : X → Matrix n n ℂ := fun y ↦ V y * ((U y)⁻¹).val
  have hV : ContinuousOn V W := fun y hy ↦ (hnear hy).1.continuousWithinAt
  have hR : ContinuousOn R W := hV.mul hUi.continuousOn
  let T : Set (Matrix n n ℂ) :=
    Set.range (fun A : Matrix n n ℚ ↦ A.map (algebraMap ℚ ℂ))
  have : Countable (Matrix n n ℚ) := inferInstanceAs (Countable (n → n → ℚ))
  let : MetricSpace (Matrix n n ℂ) := inferInstanceAs (MetricSpace (n → n → ℂ))
  have hT : T.Countable := Set.countable_range _
  have hRT : Set.MapsTo R W T := by
    intro y hy
    obtain ⟨g, hg⟩ := (hnear hy).2
    refine ⟨g.val, ?_⟩
    dsimp [R]
    rw [hg, mul_assoc]
    simp
  have hconst : (R '' W).Subsingleton :=
    hT.isTotallyDisconnected _ hRT.image_subset
      (hWpath.isConnected.isPreconnected.image R hR)
  obtain ⟨g, hg⟩ := (hnear hxW).2
  have hRx : R x = g.val.map (algebraMap ℚ ℂ) := by
    dsimp [R]
    rw [hg, mul_assoc]
    simp
  refine ⟨g⁻¹, Filter.mem_of_superset hW fun y hy ↦ ?_⟩
  have hRy : R y = g.val.map (algebraMap ℚ ℂ) :=
    (hconst (Set.mem_image_of_mem R hy) (Set.mem_image_of_mem R hxW)).trans hRx
  have hVy : V y = g.val.map (algebraMap ℚ ℂ) * (U y).val := by
    calc
      V y = R y * (U y).val := by simp [R, mul_assoc]
      _ = g.val.map (algebraMap ℚ ℂ) * (U y).val := by rw [hRy]
  change (U y).val = (g⁻¹).val.map (algebraMap ℚ ℂ) * V y
  rw [hVy, ← mul_assoc, GeneralLinearGroup.coe_inv,
    GeneralLinearGroup.coe_map_inv_mul_map, one_mul]

end SectionConjecture.LogBound.PlaneAnchor.Transport
