import SectionConjecture.LogBound.PlaneAnchor.PlaneCoordinates
import SectionConjecture.LogBound.PlaneAnchor.PlaneAtlas

/-!
# An atlas carrying the prescribed boundary readings
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Set

/-- Retain every label in the restriction to plane coordinates. -/
theorem PlaneCover.seam_atlas {B X I T ι J : Type} [NormedAddCommGroup B]
    [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B]
    [TopologicalSpace X] {π : X → B} {D : Set X} {L : I → B → T → X}
    (P : PlaneCover π ι) (x : J → X) (ha : ∀ j, P.Adapted D L (x j)) :
    ∃ a : J → OpenPartialHomeomorph X (B × ℂ),
      (∀ i, x i ∈ (a i).source) ∧
      (∀ i y, y ∈ (a i).source → (a i y).1 = π y) ∧
      (∀ i k y, y ∈ (a i).source → y ∈ (a k).source →
        ContDiffAt ℝ 1 (a k ∘ (a i).symm) (a i y)) ∧
      ∀ i, SeamChart π D L (a i) := by
  choose c hc U hU G hv hr using ha
  obtain ⟨e, hs, he, -, ht⟩ := plane_atlas π x U hU (fun j => P.equation (c j)) G
    (fun j => P.chart (c j)) hc (fun j => P.base (c j)) (fun j => (hv j).1)
    (fun j => (hv j).2) (fun i k => P.overlap (c i) (c k))
  refine ⟨e, fun i => (hs i).1, fun i y hy => by rw [he i y hy], ht, fun i => ?_⟩
  exact (hr i).chart (fun y hy => ((hs i).2 hy).1) fun y hy => by rw [he i y hy]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
