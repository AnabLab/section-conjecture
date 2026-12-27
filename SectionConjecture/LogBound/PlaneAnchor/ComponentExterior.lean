import SectionConjecture.LogBound.PlaneAnchor.ComponentBasis
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Move the same component loops to the smoothing

Choose one radius for the finitely many branch charts after choosing the
loops. Every smaller deletion keeps the complete loops in the exterior.
The base point is protected even if the family of loops is empty.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.ComponentBasis

open Set Filter Topology

variable {B X : Type} [DecidableEq B] [TopologicalSpace X]
    {S : Set X} (A : ComponentBasis B S)

include A in
/-- Only the portions of the charts near their centres matter. -/
theorem small_exteriors [Finite B] [T2Space X] {P E : Type} [Finite P] [NormedAddCommGroup E]
    (D : P → E → X) (hD : ∀ j, ContinuousAt (D j) 0) (h0 : ∀ j, D j 0 ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ V : Set X,
      (∀ x, x ∉ V → ∃ j z, ‖z‖ ≤ r ∧ D j z = x) →
      A.x ∈ V ∧ ∀ i t, A.q i t ∈ V := by
  let K : Set X := insert A.x (⋃ i, range (A.q i))
  have hc : IsCompact K :=
    (isCompact_iUnion fun i => isCompact_range (A.q i).continuous).insert A.x
  have hd (j : P) : D j 0 ∈ Kᶜ := by
    rintro (h | h)
    · exact A.hx (h ▸ h0 j)
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨t, ht⟩ := hi
    exact A.avoids i t (ht.symm ▸ h0 j)
  have he : ∀ᶠ z in 𝓝 (0 : E), ∀ j, D j z ∈ Kᶜ :=
    eventually_all.mpr fun j => (hD j).eventually_mem (hc.isClosed.isOpen_compl.mem_nhds (hd j))
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨r, hr, fun V hV => ?_⟩
  have sub : K ⊆ V := by
    intro x hx
    by_contra hn
    obtain ⟨j, z, hz, rfl⟩ := hV x hn
    exact h (show z ∈ Metric.closedBall (0 : E) r by
      rwa [Metric.mem_closedBall, dist_zero_right]) j hx
  exact ⟨sub (mem_insert _ _), fun i t =>
    sub (Or.inr (mem_iUnion.mpr ⟨i, t, rfl⟩))⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.ComponentBasis
