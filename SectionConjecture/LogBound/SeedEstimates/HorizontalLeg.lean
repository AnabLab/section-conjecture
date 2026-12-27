import SectionConjecture.LogBound.SeedEstimates.LeftFrame

/-!
# The horizontal frame of a marked leg

The period at the centre is constant on the parameter disc. The ready
window bounds it in both directions, so passing to horizontal de Rham
coordinates preserves uniformity. Multiplying back recovers the original
marked frame exactly.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability HodgeMetric
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current] {n : Type} [DecidableEq n] [Fintype n]
    (Y : HodgeEstimate n)

/-- De Rham coordinates, with the period matrix removed at the centre. -/
def horizontalLeg (y : Y.B.D.Mark) (a : Y.ι → ℂ) (s : ℂ) :=
  ((Y.c.P y)⁻¹).val * legFrame Y y a s

theorem period_horizontalLeg (y : Y.B.D.Mark) (a : Y.ι → ℂ) (s : ℂ) :
    (Y.c.P y).val * horizontalLeg Y y a s = legFrame Y y a s := by
  rw [horizontalLeg, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

variable {Y} {d : ℕ} {α : Type} {W : Set α} {u : ℝ} {m : ℕ}

theorem centre_cost [HodgeMetric.Rules] (h : Y.Good d)
    {y : Y.B.D.Mark} (hr : Y.Ready y u) :
    both (Y.c.P y) ≤ Real.exp (Y.K * u) := by
  have hn := h.neighborhood hr (a := 0) (by simpa using (Real.exp_pos u).le)
  obtain ⟨_, _, _, _, _, hc, _⟩ := hn 0 (by simpa using Real.exp_pos _)
  simpa only [leg_zero] using hc

theorem horizontal_bounds [HodgeMetric.Rules] (h : Y.Good d)
    (centre : α → Y.B.D.Mark) (dir : α → Y.ι → ℂ)
    (hr : ∀ x ∈ W, Y.Ready (centre x) u) (ha : ∀ x ∈ W, ‖dir x‖ ≤ Real.exp u)
    (e : n ≃ Fin m) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ FrameFamilyBounds W (Y.e ∘ e.symm)
      (fun x s => (horizontalLeg Y (centre x) (dir x) s).submatrix e.symm e.symm) r C := by
  obtain ⟨r, C, hr₀, _, hb⟩ := legFrame_family_bounds h centre dir hr ha e
  let A (x : α) := ((Y.c.P (centre x))⁻¹).val.submatrix e.symm e.symm
  have bound x (hx : x ∈ W) := centre_cost h (hr x hx)
  obtain ⟨L,hL,hb'⟩ := hb.left_mul (K := Real.exp (Y.K * u)) A
    (fun x _ => (Matrix.isUnit_submatrix_equiv _ _).mpr ((Y.c.P (centre x))⁻¹).isUnit)
    (by
      intro x hx i j
      exact (Matrix.norm_entry_le_entrywise_sup_norm ((Y.c.P (centre x))⁻¹).val
        (i := e.symm i) (j := e.symm j)).trans
        ((le_max_right _ _).trans (bound x hx)))
    (by
      intro x hx i j
      unfold A
      rw [Matrix.inv_submatrix_equiv, ← Matrix.coe_units_inv, inv_inv]
      exact (Matrix.norm_entry_le_entrywise_sup_norm (Y.c.P (centre x)).val
        (i := e.symm i) (j := e.symm j)).trans
        ((le_max_left _ _).trans (bound x hx)))
  refine ⟨r,L,hr₀,hL,?_⟩
  simpa only [A, horizontalLeg, Matrix.submatrix_mul_equiv] using hb'

end SectionConjecture.LogBound.SeedEstimates
