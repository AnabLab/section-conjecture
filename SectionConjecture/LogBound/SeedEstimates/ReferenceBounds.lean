import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcSamples
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Polarization

/-!
# Uniform depth at complex reference markings

The compact subcharts of trmark 122–149 are used at the actual complex
arguments. Take the bounds of the reference frames before applying any
changes of level marking. No field of definition for a centre is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Availability
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current] {n : Type} [Fintype n] [DecidableEq n]
  (X : HodgeEstimate n) {d : ℕ}

private theorem continuous_coeffs (M : Matrix n n X.B.A) :
    Continuous (fun y => M.map (faceVal X.B y)) := by
  apply continuous_matrix
  intro i j
  exact (Sol.continuous_apply (M i j)).comp (X.B.base.pt.continuous.comp X.B.D.loc.continuous)

omit [Tangent.Current] in
private theorem continuousOn_inv {Y : Type} [TopologicalSpace Y] {f : Y → Matrix n n ℂ}
    (hf : Continuous f) {s : Set Y} (hu : ∀ y ∈ s, IsUnit (f y)) :
    ContinuousOn (fun y => (f y)⁻¹) s := by
  intro y hy
  have hi := continuousAt_matrix_inv (f y) (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext; simp]
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp (hu y hy)).ne_zero)
  exact (hi.comp hf.continuousAt).continuousWithinAt

theorem continuousOn_floor (h : X.Good d) (W : Set X.B.D.Mark)
    (hu : ∀ y ∈ W, IsUnit (X.frame y)) : ContinuousOn X.floor W := by
  have hf : Continuous X.frame := continuous_coeffs X X.g
  have hj : ∀ y ∈ W, IsUnit (X.V.J.map (faceVal X.B y)) :=
    fun y _ => X.c.J_unit h.periodVariation y
  exact (continuous_bulk X.B).continuousOn.sup ((continuousOn_inv hf hu).norm.sup
    (continuousOn_inv (continuous_coeffs X X.V.J) hj).norm)

/-- One depth for the reference comparison in both directions, the
adapted frame, the entire input floor and the straight direction. -/
theorem uniform_ready (h : X.Good d)
    (W : Set X.B.D.Mark) (hc : IsCompact W) (hs : W ⊆ X.S)
    (hu : ∀ y ∈ W, IsUnit (X.frame y)) (a : X.ι → ℂ) :
    ∃ u : ℝ, 1 ≤ u ∧ ‖a‖ ≤ Real.exp u ∧ ∀ y ∈ W,
      X.Ready y u ∧ both (X.c.P y) ≤ Real.exp u ∧ ‖X.frame y‖ ≤ Real.exp u := by
  have hf : Continuous X.frame := continuous_coeffs X X.g
  have hp : Continuous (fun y => both (X.c.P y)) :=
    (Units.continuous_val.comp X.c.cont).norm.max
      (Units.continuous_val.comp X.c.cont.inv).norm
  obtain ⟨b, hb⟩ := hc.bddAbove_image
    ((continuousOn_floor X h W hu).sup (hp.max hf.norm).continuousOn)
  let u := max 1 (max ‖a‖ b)
  have he : u ≤ Real.exp u :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
  refine ⟨u, le_max_left _ _, (le_max_of_le_right (le_max_left _ _)).trans he, ?_⟩
  intro y hy
  have bound : max (X.floor y) (max (both (X.c.P y)) ‖X.frame y‖) ≤ Real.exp u :=
    (hb ⟨y, hy, rfl⟩).trans ((le_max_of_le_right (le_max_right _ _)).trans he)
  rcases max_le_iff.mp bound with ⟨hy', rest⟩
  exact ⟨⟨hs hy, hu _ hy, le_max_left _ _, hy'⟩, max_le_iff.mp rest⟩

end SectionConjecture.LogBound.SeedEstimates
