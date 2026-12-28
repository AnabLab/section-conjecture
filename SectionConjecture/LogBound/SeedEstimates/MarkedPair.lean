import SectionConjecture.LogBound.SeedEstimates.ArmData
import SectionConjecture.LogBound.SeedEstimates.PairedChange

/-!
# Recovering the marked Betti frame

For both arms over the same centre we use the same period matrix.
The paired change and its inverse have one bound on the window.
Multiplication by this change gives the two marked frames in their
original order throughout the horizontal disc.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability HodgeMetric
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open NodeFrame
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current] {n : Type} [DecidableEq n] [Fintype n]
    (Y : HodgeEstimate n) {α : Type} {m k : ℕ} (e : n ≃ Fin m)
    (t : Fin k ≃ Fin m × Fin m)

/-- Periods at the prescribed centre in the arm numbering. -/
def periodArm (y : Y.B.D.Mark) :=
  (Y.c.P y).val.submatrix e.symm e.symm

/-- The marked Betti change, constant in the disc variable. -/
def pairPeriod (y : Y.B.D.Mark) :=
  pairMatrix t (periodArm Y e y) (periodArm Y e y)

theorem period_arm (centre : α → Y.B.D.Mark) (dir : α → Y.ι → ℂ) (x : α) (s : ℂ) :
    periodArm Y e (centre x) * arm Y centre dir e x s =
      (legFrame Y (centre x) (dir x) s).submatrix e.symm e.symm := by
  rw [periodArm, arm, Matrix.submatrix_mul_equiv, period_horizontalLeg]

theorem period_pair (centre : α → Y.B.D.Mark) (dir dir' : α → Y.ι → ℂ) (x : α) (s : ℂ) :
    pairPeriod Y e t (centre x) *
      pairMatrix t (arm Y centre dir e x s) (arm Y centre dir' e x s) =
    pairMatrix t ((legFrame Y (centre x) (dir x) s).submatrix e.symm e.symm)
      ((legFrame Y (centre x) (dir' x) s).submatrix e.symm e.symm) := by
  rw [pairPeriod, ← pairMatrix_mul, period_arm, period_arm]

theorem pairPeriod_unit (y : Y.B.D.Mark) : IsUnit (pairPeriod Y e t y) := by
  have hu : IsUnit (periodArm Y e y) := (Matrix.isUnit_submatrix_equiv _ _).mpr (Y.c.P y).isUnit
  exact pairMatrix_unit t hu hu

variable {Y} {d : ℕ} {u : ℝ}

theorem pairPeriod_bounds [HodgeMetric.Rules] (h : Y.Good d) {y : Y.B.D.Mark}
    (hr : Y.Ready y u) :
    (∀ i j, ‖pairPeriod Y e t y i j‖ ≤ Real.exp (Y.K * u) * Real.exp (Y.K * u)) ∧
    (∀ i j, ‖(pairPeriod Y e t y)⁻¹ i j‖ ≤ Real.exp (Y.K * u) * Real.exp (Y.K * u)) := by
  have hu : IsUnit (periodArm Y e y) := (Matrix.isUnit_submatrix_equiv _ _).mpr (Y.c.P y).isUnit
  have hP := centre_cost h hr
  have hb : ∀ i j, ‖periodArm Y e y i j‖ ≤ Real.exp (Y.K * u) := fun i j =>
    (Matrix.norm_entry_le_entrywise_sup_norm (Y.c.P y).val
      (i := e.symm i) (j := e.symm j)).trans ((le_max_left _ _).trans hP)
  have hi : ∀ i j, ‖(periodArm Y e y)⁻¹ i j‖ ≤ Real.exp (Y.K * u) := by
    intro i j
    rw [periodArm, Matrix.inv_submatrix_equiv, ← Matrix.coe_units_inv]
    exact (Matrix.norm_entry_le_entrywise_sup_norm ((Y.c.P y)⁻¹).val
      (i := e.symm i) (j := e.symm j)).trans ((le_max_right _ _).trans hP)
  exact pairMatrix_bounds t hu hu hb hi hb hi

/-- The very same radius works in the original marked Betti coordinates. -/
theorem marked_bounds [HodgeMetric.Rules] (h : Y.Good d) {W : Set α}
    (centre : α → Y.B.D.Mark) (dir dir' : α → Y.ι → ℂ)
    (hr : ∀ x ∈ W, Y.Ready (centre x) u)
    {D : Fin k → ℤ} {r C : ℝ}
    (hb : FrameFamilyBounds W D (fun x s =>
      pairMatrix t (arm Y centre dir e x s) (arm Y centre dir' e x s)) r C) :
    ∃ L : ℝ, 0 < L ∧ FrameFamilyBounds W D (fun x s =>
      pairMatrix t ((legFrame Y (centre x) (dir x) s).submatrix e.symm e.symm)
        ((legFrame Y (centre x) (dir' x) s).submatrix e.symm e.symm)) r L := by
  obtain ⟨L, hL, hF⟩ := hb.left_mul (fun x => pairPeriod Y e t (centre x))
    (fun _ _ => pairPeriod_unit Y e t _)
    (fun x hx => (pairPeriod_bounds e t h (hr x hx)).1)
    (fun x hx => (pairPeriod_bounds e t h (hr x hx)).2)
  exact ⟨L, hL, by simpa only [period_pair] using hF⟩

end SectionConjecture.LogBound.SeedEstimates
