import Mathlib.Analysis.Normed.Group.Basic

/-!
# A common radius for compact families

Trperiod 981–1013. First obtain a ball in the increments on a
neighbourhood of each parameter. Then use compactness to choose
a single positive radius for every parameter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open Filter Topology

variable {Y : Type} [TopologicalSpace Y]

/-- A product neighbourhood contains a fixed ball in the second variable
for all nearby values of the first variable. -/
theorem local_ball {V : Type} [NormedAddCommGroup V] (y : Y) (Q : Y × V → Prop)
    (hQ : ∀ᶠ w in 𝓝 (y, (0 : V)), Q w) :
    ∃ r > 0, ∀ᶠ y' in 𝓝 y, ∀ z ∈ Metric.ball (0 : V) r, Q (y', z) := by
  obtain ⟨U, hU, W, hW, h⟩ := mem_nhds_prod_iff.mp hQ
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨r, hr, ?_⟩
  filter_upwards [hU] with y' hy' z hz
  exact h ⟨hy', hs hz⟩

/-- Uniformize a local radius when the condition persists under
shrinking to any smaller positive radius. -/
theorem common_radius (hY : IsCompact (Set.univ : Set Y)) (P : Y → ℝ → Prop)
    (mono : ∀ y r s, 0 < s → s ≤ r → P y r → P y s)
    (h : ∀ y, ∃ r > 0, ∀ᶠ y' in 𝓝 y, P y' r) :
    ∃ r > 0, ∀ y, P y r := by
  suffices ∃ r > 0, ∀ y ∈ (Set.univ : Set Y), P y r by simpa using this
  refine hY.induction_on (p := fun S => ∃ r > 0, ∀ y ∈ S, P y r)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro _ _ hs ⟨r, hr, H⟩
    exact ⟨r, hr, fun y hy => H y (hs hy)⟩
  · rintro _ _ ⟨r, hr, H⟩ ⟨s, hs, G⟩
    have ht := lt_min hr hs
    exact ⟨min r s, ht, fun y hy => hy.elim
      (fun h => mono y r _ ht (min_le_left _ _) (H y h))
      (fun h => mono y s _ ht (min_le_right _ _) (G y h))⟩
  · intro y _
    obtain ⟨r, hr, H⟩ := h y
    exact ⟨{z | P z r}, mem_nhdsWithin_of_mem_nhds H, r, hr, fun _ hz => hz⟩

end SectionConjecture.LogBound.TraceCharts
