import SectionConjecture.LogBound.PlaneAnchor.KeepOuter
import SectionConjecture.LogBound.PlaneAnchor.ExteriorLift

/-!
# Matching the motion of the exterior to a turn on the collar

One bidisk gives three cutoffs. The inner cutoff removes the node,
the middle one delimits the support of the final turn, and the outer
one bounds the exterior return on the central fibre.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Filter Topology Metric OAI.NumberTheory.Transcendence.Betti

variable {X : Type} [TopologicalSpace X]
  (e : OpenPartialHomeomorph X (ℂ × ℂ))

/-- The complement of the open bidisk. -/
def exterior (r : ℝ) : Set X := (e.source ∩ e ⁻¹' ball 0 r)ᶜ

theorem mem_exterior {r : ℝ} {x : X} :
    x ∈ exterior e r ↔ (x ∈ e.source → r ≤ ‖e x‖) := by
  simp [exterior, not_and]

theorem closed_exterior (r : ℝ) : IsClosed (exterior e r) :=
  (e.isOpen_inter_preimage isOpen_ball).isClosed_compl

/-- The closed bidisk inside the chart. -/
def filled (r : ℝ) : Set X := e.symm '' closedBall 0 r

theorem mem_filled {r : ℝ} (hr : closedBall 0 r ⊆ e.target) {x : X} :
    x ∈ filled e r ↔ x ∈ e.source ∧ ‖e x‖ ≤ r := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨e.map_target (hr hq), by rw [e.right_inv (hr hq)]; simpa using hq⟩
  · rintro ⟨hx, he⟩
    exact ⟨e x, by simpa using he, e.left_inv hx⟩

theorem closed_filled [T2Space X] {r : ℝ} (hr : closedBall 0 r ⊆ e.target) :
    IsClosed (filled e r) :=
  ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_invFun.mono hr)).isClosed

/-- A lift for all small source and target parameters. It is prescribed
on the band from half to one radius and keeps an exterior return away
from the middle closed bidisk. -/
theorem exterior_bands [T4Space X] (π : X → ℂ) (hp : IsProperMap π)
    (prod : ∀ x ∈ e.source, π x = (e x).1 * (e x).2)
    (move : ∀ x, π x = 0 → (x ∈ e.source → e x ≠ 0) → CanMove π ∅ x)
    {r : ℝ} (hr : 0 < r) (hc : closedBall 0 r ⊆ e.target) :
    ∃ H : X × ℂ → X, (∀ x, H (x, π x) = x) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ∀ x, π x = p.1 →
        (x ∈ exterior e (r / 4) → ContinuousAt H (x, p.2) ∧ π (H (x, p.2)) = p.2) ∧
        (x ∈ exterior e (r / 2) ∩ filled e r → H (x, p.2) = keepOuter e (x, p.2)) ∧
        (x ∈ exterior e r → H (x, p.2) ∉ filled e (r / 2)) := by
  have hc' : closedBall 0 (r / 2) ⊆ e.target :=
    (closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans hc
  refine exterior_lift π hp (closed_exterior e (r / 4))
    ((closed_exterior e (r / 2)).inter (closed_filled e hc)) (closed_exterior e r)
    (closed_filled e hc').isOpen_compl ?_ ?_ ?_ (keepOuter e) ?_
  · intro x hx
    exact (mem_exterior e).mpr fun h => le_trans (by linarith : r / 4 ≤ r)
      ((mem_exterior e).mp hx h)
  · intro x hx he
    obtain ⟨h, hu⟩ := (mem_filled e hc').mp he
    linarith [(mem_exterior e).mp hx h]
  · intro x hx ht
    refine move x ht fun h hz => ?_
    have hle := (mem_exterior e).mp hx h
    rw [hz, norm_zero] at hle
    linarith
  · intro x hx ht
    have hs := ((mem_filled e hc).mp hx.2).1
    refine keepOuter_near e π prod hs ht ?_
    intro hz
    have hle := (mem_exterior e).mp hx.1 hs
    rw [hz, norm_zero] at hle
    linarith

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
