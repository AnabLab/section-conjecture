import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.Blaschke
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine

/-!
# An inverse disk for a translated punctured line

For the vertical comparison in trcal 289–312 and [M] 8121–8227,
remove zero and the inverse images of the specialized punctures.
As in OAI's `Transit.lakeshore`, count these points before selecting
the mode count. Here the punctures come directly from the line of
a marked chart and we allow an arbitrary translation and centre phase.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
open Real Metric

private theorem inverse_far (p z : ℂ) (hs : 4 * ‖p‖ ≤ 1)
    (h : z ≠ 0 → 4 * ‖p‖ ≤ ‖p / z - 1‖) :
    2 * (‖p‖ * ‖p‖) ≤ dist z p := by
  by_cases small : ‖z‖ ≤ ‖p‖ / 2
  · have tri := dist_triangle 0 z p
    rw [dist_zero_left, dist_zero_left] at tri
    nlinarith [norm_nonneg p]
  have pos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) (not_le.mp small)
  have bound := h (norm_pos_iff.mp pos)
  rw [div_sub_one (norm_pos_iff.mp pos), norm_div, le_div_iff₀ pos, ← dist_eq_norm,
    dist_comm] at bound
  nlinarith [norm_nonneg p]

/-- At depth `R`, suppose the line is clear within four cusp radii
of each of the two ends, allowing a puncture at the cusp itself.
There is one disk for all lifts and all modes. Its loss is at most
twice the depth per deleted point, with one extra point for infinity. -/
theorem exists_disk {A : Type} [CommRing A] (C : PuncturedLineData A)
    (a : A →+* ℂ) (c p : ℂ) (halo : CircleQuotient) (R : ℝ)
    (hp : ‖p‖ = exp (-R)) (hs : 4 * ‖p‖ ≤ 1)
    (hc : ∀ i ∈ C.holes, a i = c ∨ 4 * ‖p‖ ≤ ‖a i - c‖)
    (hu : ∀ i ∈ C.holes, 4 * ‖p‖ ≤ ‖a i - c - 1‖) :
    ∃ B : BlaschkeData, B.cp = p ∧ B.halo = halo ∧
      B.dark ≤ (C.holes.card + 1 : ℝ) * (2 * R) ∧
      (∀ z ∈ B.field, z ≠ 0) ∧ (∀ z ∈ B.field, ∀ i ∈ C.holes, c + B.cp / z ≠ a i) := by
  classical
  have pos := exp_pos (-R)
  have nz : p ≠ 0 := norm_pos_iff.mp (by rwa [hp])
  let H := insert (0 : ℂ) (C.holes.image fun i => p / (a i - c))
  have small (z) (hz : z ∈ H) : z ∈ inside := by
    apply mem_ball_zero_iff.mpr
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rcases hc i hi with he | h
    · simp [he]
    rw [norm_div, div_lt_iff₀ (by linarith : 0 < ‖a i - c‖)]
    linarith
  have far (z) (hz : z ∈ H) : 2 * exp (-(2 * R)) ≤ dist z p := by
    rw [show -(2 * R) = -R + -R by ring, exp_add, ← hp]
    refine inverse_far p z hs fun hz' => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hz).resolve_left hz')
    rw [div_div_cancel₀ nz]
    exact hu i hi
  let B : BlaschkeData := {
    cp := p
    holes := H
    small := small
    halo := halo
    cp_ne := fun h => by
      have := far p h
      rw [dist_self] at this
      linarith [exp_pos (-(2 * R))]
    cp_inside := mem_ball_zero_iff.mpr (by linarith)
  }
  refine ⟨B, rfl, rfl, (B.dark_le far).trans ?_, ?_, ?_⟩
  · have depth : 0 ≤ R := by
      have := exp_le_one_iff.mp (show exp (-R) ≤ 1 by linarith)
      linarith
    have card : H.card ≤ C.holes.card + 1 :=
      (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1)
    exact mul_le_mul_of_nonneg_right (by change (H.card : ℝ) ≤ _; exact_mod_cast card)
      (by positivity)
  · rintro _ hz rfl
    exact hz.2 (Finset.mem_insert_self ..)
  · intro z hz i hi he
    have eq : a i - c = p / z := by rw [← he]; exact add_sub_cancel_left _ _
    apply hz.2
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, by
      rw [eq, div_div_cancel₀ nz]⟩)

end
end SectionConjecture.LogBound.MovingGates.Vertical
