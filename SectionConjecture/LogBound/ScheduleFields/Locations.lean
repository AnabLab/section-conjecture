import SectionConjecture.LogBound.ScheduleFields.Grid

/-!
# Actual chart locations for the field estimate

[A, G.12 and H.9], Appendix A, Proposition A.1
(`prop:ucal`), erratum A-1. At a location keep the chosen
variation, the common band, cover, vertices and lift data.
No analytic fee estimate enters the location.
-/

namespace SectionConjecture.LogBound.ScheduleFields

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec SurfaceMetric LimitStates Schanuel.MovingFlags
open Filter Topology
open scoped UpperHalfPlane
open Flags RetainedTests Variation

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}

namespace Frame.Budget

variable {F : Frame r N} (b : F.Budget d)

/-- The coefficient in units of the two-hole estimate. -/
def rate (i : ℕ) := b.e i / (Real.log (F.Z.K.height i) / F.Z.K.height i)

/-- A location and its geometric chart estimates. The separation
constant c is independent of the grid cost. -/
structure Location (F : Frame r N) (d : ℕ) (a c : ℝ) (i : ℕ) where
  variation : Variation.Pure N d
  band : Region
  cover : Variation.Cover variation band
  x : ℍ
  y : ℍ
  area : variation.g.area.real Set.univ ≤ a
  straits : Straits variation.U (variation.p x) (variation.p y) c (F.Z.K.height i)

variable {a c : ℝ} {i : ℕ} (v : Location F d a c i)

/-- Edge obtained from the actual restriction of the Hodge
field to the given band and the chosen two vertices. -/
def edge : Hole.Edge := by
  let _ := F.spry i
  exact v.cover.edge (b.fields i) v.x v.y

/-- The field and the chart together provide all estimates
for the two-hole inequality at the original squared scale. -/
theorem bounds :
    (b.edge v).Bounds (max c b.C) ((r.scale i ^ 2 : ℕ) : ℝ) a (b.rate i) := by
  let _ := F.spry i
  rw [← F.height]
  have hk := (zero_lt_one.trans (F.one i)).le
  exact v.cover.bounds (b.fields i)
    (Variation.straits v.straits hk (le_max_left _ _)) v.area
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hk))
    (le_of_eq (div_mul_cancel₀ _ (F.unit_pos i).ne').symm)

end Frame.Budget

end
end SectionConjecture.LogBound.ScheduleFields
