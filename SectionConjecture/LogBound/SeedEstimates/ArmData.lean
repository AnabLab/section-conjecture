import SectionConjecture.LogBound.SeedEstimates.HorizontalLeg
import SectionConjecture.LogBound.SeedEstimates.LeafMatrices
import SectionConjecture.LogBound.SeedEstimates.GradedChoice
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TaylorExpansion

/-!
# Bounded legs with a single horizontal Taylor frame

The period at each marked centre is removed in the horizontal
coordinates. Its inverse and the numbered adapted frame are taken
at the same mark. A prescribed coordinate order is kept for all
evaluations of the family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability HodgeMetric
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Matrix NodeFrame
open scoped PowerSeries

variable [Tangent.Current] {n : Type} [Fintype n] [DecidableEq n]
    (Y : HodgeEstimate n) {α : Type} {m : ℕ}

/-- One numbering of the moving frame on every leg. -/
def arm (centre : α → Y.B.D.Mark) (dir : α → Y.ι → ℂ) (e : n ≃ Fin m)
    (x : α) (s : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (horizontalLeg Y (centre x) (dir x) s).submatrix e.symm e.symm

variable {Y} {d : ℕ} {u : ℝ} {R : Type} [CommRing R]

theorem arm_data [HodgeMetric.Rules] (h : Y.Good d) {W : Set α} (φ : α → R →+* ℂ)
    (centre : α → Y.B.D.Mark) (dir : α → Y.ι → ℂ)
    (hr : ∀ x ∈ W, Y.Ready (centre x) u) (ha : ∀ x ∈ W, ‖dir x‖ ≤ Real.exp u)
    (e : n ≃ Fin m) (A : Matrix n n R⟦X⟧) (hu : IsUnit A)
    (ht : ∀ x ∈ W, HasTaylorMatrix (horizontalLeg Y (centre x) (dir x))
        (A.map (PowerSeries.map (φ x)))) :
    IsUnit (A.submatrix e.symm e.symm) ∧
    HasSeriesFrame W φ (A.submatrix e.symm e.symm) (arm Y centre dir e) ∧
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ FrameFamilyBounds W (Y.e ∘ e.symm) (arm Y centre dir e) r C := by
  refine ⟨(Matrix.isUnit_submatrix_equiv _ _).mpr hu, ?_,
    horizontal_bounds h centre dir hr ha e⟩
  exact fun x hx i j => (ht x hx (e.symm i) (e.symm j)).2

end SectionConjecture.LogBound.SeedEstimates
