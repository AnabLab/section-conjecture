import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Contraction on a closed ultrametric ball with a constraint

For the lift in Proposition 12.1 the extra constraint fixes the
evaluation at zero along the segment between the two parameters.
-/

open Metric IsUltrametricDist

namespace SectionConjecture.LogBound.Branches

variable {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]

theorem constrained {f : B → B} {U : Set B} {w : B} {r c : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hc' : c < 1)
    (hu : IsClosed U) (hw : w ∈ U) (hmap : Set.MapsTo f U U)
    (h₀ : ‖f w - w‖ ≤ r)
    (hl : ∀ y z, ‖y - w‖ ≤ r → ‖z - w‖ ≤ r → ‖f y - f z‖ ≤ c * ‖y - z‖) :
    ∃ y ∈ U, ‖y - w‖ ≤ r ∧ f y = y := by
  let S := U ∩ closedBall w r
  have closed : IsComplete S := (hu.inter isClosed_closedBall).isComplete
  have base : w ∈ S := ⟨hw, mem_closedBall_self hr⟩
  have bound {y : B} (hy : y ∈ S) : ‖y - w‖ ≤ r := by
    rw [← dist_eq_norm]
    exact hy.2
  have maps : Set.MapsTo f S S := by
    intro y hy
    refine ⟨hmap hy.1, ?_⟩
    rw [mem_closedBall, dist_eq_norm, ← sub_add_sub_cancel (f y) (f w) w]
    apply (norm_add_le_max ..).trans
    refine max_le ((hl _ _ (bound hy) (bound base)).trans ?_) h₀
    exact (mul_le_of_le_one_left (norm_nonneg _) hc'.le).trans (bound hy)
  let C : NNReal := ⟨c, hc⟩
  have h : ContractingWith C (maps.restrict f S S) := by
    refine ⟨hc', LipschitzWith.of_dist_le_mul ?_⟩
    intro y z
    change dist (f y.val) (f z.val) ≤ c * dist y.val z.val
    rw [dist_eq_norm, dist_eq_norm]
    exact hl _ _ (bound y.property) (bound z.property)
  obtain ⟨y, hy, hf, _⟩ := ContractingWith.exists_fixedPoint' closed maps h base
    (edist_ne_top _ _)
  exact ⟨y, hy.1, bound hy, hf⟩

end SectionConjecture.LogBound.Branches
