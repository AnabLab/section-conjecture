import SectionConjecture.LogBound.ScheduleFields.Transport

/-!
# The same two disks for energy and transport

[M, lines 7163–7189 and 8021–8047], [A, H.9] and
Appendix A, Proposition A.1 (`prop:ucal`). Enlarge the fixed
chart constant to include the coordinate bound and the
finite truncation parameters, then take the common depth.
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

open HodgeBounds HodgeBounds.Lift Amplitude
open Schanuel ShiftedLattice
local instance : Rebate := Rebate.holds

open TopologicalSpace Metric

omit [Digit] in
/-- A unit of extra depth suffices at every height above one. -/
theorem separated {U : Opens ℂ} {x y : ℂ} {C D k : ℝ}
    (hd : C + 1 ≤ D) (hk : 1 < k) (h : Straits U x y C k) :
    Twins U x y (-D * k) := by
  have he : 2 * Real.exp (-D * k) < Real.exp (-C * k) := by
    calc
      _ < Real.exp k * Real.exp (-D * k) :=
          mul_lt_mul_of_pos_right (by linarith [Real.add_one_le_exp k]) (Real.exp_pos _)
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp, show k + -D * k = (1 - D) * k by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (zero_lt_one.trans hk).le
  have hr : Real.exp (-D * k) < Real.exp (-C * k) := by linarith [Real.exp_pos (-D * k)]
  exact ⟨(closedBall_subset_ball hr).trans h.ball_left,
    (closedBall_subset_ball hr).trans h.ball_right, he.trans_le h.sep⟩

namespace Frame.Budget.Location

variable {F : Frame r N} {a c C D : ℝ} {i : ℕ} (v : Location F d a c i)

/-- Transport uses the projections of precisely the same
two lifts on the chosen trivializing cover. -/
theorem coords (hc : c ≤ C) (hl : ‖(v.variation.p v.x : ℂ)‖ ≤ C)
    (hr : ‖(v.variation.p v.y : ℂ)‖ ≤ C) (hd : C + 1 ≤ D) :
    let q := v.cover.r
    Edges v.variation.U (q.b (q.q v.x)) (q.b (q.q v.y)) C (F.Z.fuel i).k ∧
      Twins v.variation.U (q.b (q.q v.x)) (q.b (q.q v.y)) (-D * (F.Z.fuel i).k) := by
  have e := Variation.straits v.straits (zero_lt_one.trans (F.one i)).le hc
  dsimp only
  rw [v.cover.r.comm, v.cover.r.comm]
  exact ⟨⟨hl, hr, e.ball_left, e.ball_right, e.sep⟩, separated hd (F.one i) e⟩

end Frame.Budget.Location

end
end SectionConjecture.LogBound.ScheduleFields
