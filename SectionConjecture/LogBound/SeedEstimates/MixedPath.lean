import SectionConjecture.LogBound.SeedEstimates.RoomCap
import SectionConjecture.LogBound.Specialize.Run

/-!
# Read both segments in the original mixed coordinates

The zero-face approach scales the passive increments. On the second
segment those increments stay fixed, σ moves on a radius, and the
d-th power of the root moves on a radius. The same outer corner of
absolute convergence therefore works at every point of both segments.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport PeriodCalibration
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open FourierGates DiagramBounds VolumeComparison Puiseux ArchSlice
open Specialize Polynomial

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire L ℓ σ} {M : w.M.RoomLift w.U} {v : w.U.Var → ℂ}

private theorem norm_mul_le (t : unitInterval) (z : ℂ) : ‖(t : ℝ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.property.2

theorem Inside.mono (hv : Inside (w := w) M v) {u : w.U.Var → ℂ}
    (hu : ∀ j, ‖u j‖ ≤ ‖v j‖) : Inside (w := w) M u := by
  intro f
  obtain ⟨z, hz, h⟩ := hv f
  exact ⟨z, hz, fun i => (hu i).trans_lt (h i)⟩

/-- First segment, including its initial point on the zero section. -/
theorem Inside.on_face (hv : Inside (w := w) M v) (π : unitInterval → w.S.A →+* ℂ)
    (axis : ∀ t, π t (w.U.u 0) = σ (w.M.q (w.U.u 0)))
    (passive : ∀ t (i : Fin w.U.g), π t (w.U.u i.succ) =
      σ (w.M.q (w.U.u i.succ)) + (t : ℝ) * v (some i.succ)) (t : unitInterval) :
    Inside (w := w) M (displacement w (eval₂RingHom (π t) 0)) := by
  apply hv.mono
  rintro (_ | j)
  · simp [displacement]
  cases j using Fin.cases with
  | zero => simp [displacement, axis]
  | succ i =>
    simp only [displacement, coe_eval₂RingHom, eval₂_C, passive, add_sub_cancel_left]
    exact norm_mul_le _ _

/-- The σ component of the ungrouped mixed point. -/
theorem sample_value (w : Wire L ℓ σ) (u : Spin) :
    subPt w.s σ (w.palette u) (some 0) = swirl (ℓ.S true) u := by
  rw [subPt, ite_eq_right w.js, ← w.sample, w.active]
  simp [Puiseux.tint, rad, PrescribedBranch.e, swirl, rim]

/-- The second segment. The passive coordinates are already at their
final values. Only the d-th power of the cusp root has to move linearly. -/
theorem Inside.on_ray (hv : Inside (w := w) M v) (β : unitInterval → w.S.A →+* ℂ)
    (r : unitInterval → ℂ)
    (power : ∀ t, r t ^ ℓ.d.val = (t : ℝ) * v none ^ ℓ.d.val)
    (axis : ∀ t, β t (w.U.u 0) =
      σ (w.M.q (w.U.u 0)) + (t : ℝ) * v (some 0))
    (passive : ∀ t (i : Fin w.U.g), β t (w.U.u i.succ) =
      σ (w.M.q (w.U.u i.succ)) + v (some i.succ)) :
    (∀ i, β 1 (w.U.u i) = σ (w.M.q (w.U.u i)) + v (some i)) ∧
      ∀ t, Inside (w := w) M (displacement w (eval₂RingHom (β t) (r t))) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using axis 1
    | succ j => exact passive 1 j
  intro t
  apply hv.mono
  rintro (_ | i)
  · simp only [displacement, coe_eval₂RingHom, eval₂_X]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) ℓ.d.pos.ne').mp
    rw [← norm_pow, ← norm_pow, power]
    exact norm_mul_le _ _
  simp only [displacement, coe_eval₂RingHom, eval₂_C]
  cases i using Fin.cases with
  | zero =>
    rw [axis, add_sub_cancel_left]
    exact norm_mul_le _ _
  | succ j => rw [passive, add_sub_cancel_left]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
