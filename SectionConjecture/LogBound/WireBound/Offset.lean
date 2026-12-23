import SectionConjecture.LogBound.WireTensor.Tails

/-!
# A displaced hub at the temperature of the first wire

[S], Proposition `prop:cloud-templates`, for the inputs to (21.4).
To check membership of the metric component, place the auxiliary hub
horizontally opposite the first wire. The distance cost of a second
wire then differs from the subtracted hub cost by a quadratic error.
-/

open Matrix

namespace SectionConjecture.LogBound.WireBound

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Tensor.Flat Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter WireTensor


/-- Distances at a horizontal offset from the first wire. -/
theorem offset_dist (v : Side) (h a b : ℝ) :
    dist (loc (v.sign * h) a) (wall b) = Real.sqrt (h ^ 2 + (a - b) ^ 2) := by
  rw [wall, dist_loc, sub_zero, mul_pow, Side.sq_sign, one_mul]

/-- The distance to the first wire is exactly the hub contribution. -/
theorem self_dist (v : Side) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    dist (loc (v.sign * h) a) (wall a) = h := by
  simp [offset_dist, Real.sqrt_sq hh.le]

/-- Uniform quadratic error for the other wire. -/
theorem offset_le (v : Side) {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    dist (loc (v.sign * h) a) (wall b) ≤ h + (a - b) ^ 2 / (2 * h) := by
  rw [offset_dist, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : 2 * h * ((a - b) ^ 2 / (2 * h)) = (a - b) ^ 2 :=
    mul_div_cancel₀ _ (by positivity)
  nlinarith [sq_nonneg ((a - b) ^ 2 / (2 * h))]

/-- The bound on the width uses only the radius of the sites. -/
theorem width_le (v : Side) {h a : ℝ} (hh : 0 < h) (ha : |a| ≤ h)
    {m : PortLayout} (hm : m.rad ≤ h) :
    width (insert (loc (v.sign * h) a) (m.sites.image wall)) ≤ 4 * h := by
  have hr := (m.rad_le_iff h).mp hm
  have hd (y : ℝ) (hy : y ∈ m.sites) :
      dist (loc (v.sign * h) a) (wall y) ≤ 3 * h := by
    apply (dist_triangle _ (wall a) _).trans
    rw [self_dist v hh, dist_wall]
    linarith [abs_sub a y, hr y hy]
  rw [width_insert_wall m.sites_nonempty]
  linarith [hd _ (m.sites.min'_mem m.sites_nonempty),
    hd _ (m.sites.max'_mem m.sites_nonempty), width_wall_le_twice hh.le hr]

end
end SectionConjecture.LogBound.WireBound
