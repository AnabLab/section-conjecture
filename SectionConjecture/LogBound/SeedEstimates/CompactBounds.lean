import SectionConjecture.LogBound.SeedEstimates.GradedChoice

/-!
# Uniform bounds for the finite tests on an image chart

For M3 of the Addendum, Proposition `prop:moving`. The values of matrix entries
and the inverse norms of chosen leading units are bounded on every compact
marked chart. The chart and either finite test family may be empty.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

variable {R : Type} [CommRing R] {α : Type} [TopologicalSpace α]

omit [CommRing R] in
private theorem finite_bound {W : Set α} (hW : IsCompact W) {T : Set R} (ht : T.Finite)
    (f : R → α → ℝ) (hf : ∀ x ∈ T, ContinuousOn (f x) W) :
    ∃ B : ℝ, 0 < B ∧ ∀ y ∈ W, ∀ x ∈ T, f x y ≤ B := by
  have h : IsCompact (⋃ x ∈ T, f x '' W) :=
    ht.isCompact_biUnion fun x hx => hW.image_of_continuousOn (hf x hx)
  obtain ⟨b, hb⟩ := h.bddAbove
  refine ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y hy x hx => ?_⟩
  exact (hb (Set.mem_iUnion₂.mpr ⟨x, hx, y, hy, rfl⟩)).trans (le_max_right _ _)

/-- The same compact chart gives upper bounds for finitely many functions
and positive lower bounds for the norms of finitely many units. -/
theorem compact_bounds (W : Set α) (hW : IsCompact W) (φ : α → R →+* ℂ)
    (hc : ∀ x, ContinuousOn (fun y => φ y x) W) (T U : Set R)
    (ht : T.Finite) (hu : U.Finite) (units : ∀ x ∈ U, IsUnit x) :
    ∃ F c : ℝ, 0 < F ∧ 0 < c ∧ (∀ y ∈ W, ∀ x ∈ T, ‖φ y x‖ ≤ F) ∧
      ∀ y ∈ W, ∀ x ∈ U, c ≤ ‖φ y x‖ := by
  obtain ⟨F, hF, hT⟩ := finite_bound hW ht (fun x y => ‖φ y x‖) (fun x _ => (hc x).norm)
  have hp (x) (hx : x ∈ U) (y) : 0 < ‖φ y x‖ :=
    norm_pos_iff.mpr ((units x hx).map (φ y)).ne_zero
  obtain ⟨B, hB, hU⟩ := finite_bound hW hu (fun x y => ‖φ y x‖⁻¹)
    (fun x hx => (hc x).norm.inv₀ fun y _ => (hp x hx y).ne')
  refine ⟨F, B⁻¹, hF, inv_pos.mpr hB, hT, fun y hy x hx => ?_⟩
  exact (inv_le_comm₀ hB (hp x hx y)).mpr (hU y hy x hx)

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
