import SectionConjecture.LogBound.ScheduleFields.Gate

/-!
# Order of the depth and mode choices

[M, lines 7175–7188 and 8021–8047], Appendix A,
Proposition A.1 (`prop:ucal`) and erratum A-1. The depth
and constant can be chosen before the finite lists and
amplitudes, under an arbitrary additional depth threshold.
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

namespace Frame.Budget

variable {F : Frame r N} {b : F.Budget d} {a c : ℝ}

/-- All constants used simultaneously for the Taylor
transport and its energy estimate. -/
structure Radii (b : F.Budget d) (c : ℝ) where
  C : ℝ
  sep : c ≤ C
  D : ℝ
  depth : C + 1 ≤ D
  adequate : Hole.Adequate (max c b.C) D
  M : ℝ
  pos : 0 < M
  price : Refund C D M

/-- Enlarge the chart bound to cover the finitely many
coordinate and truncation bounds. Only then choose the two
remaining constants. -/
theorem radii (b : F.Budget d) (c u v : ℝ) :
    ∃ h : b.Radii c, u ≤ h.C ∧ v ≤ h.D := by
  obtain ⟨D, hD, h⟩ := Hole.choose (max c b.C) (max (max c u + 1) v)
  obtain ⟨M, hm, hp⟩ := Rebate.refund (max c u) D
  exact ⟨⟨max c u, le_max_left _ _, D, (le_max_left _ _).trans hD.le, h,
    M, hm, hp⟩, le_max_right _ _, (le_max_right _ _).trans hD.le⟩

/-- The energy and realization fields used in the design.
The actual locations are supplied only after the constants. -/
def Radii.fields (h : b.Radii c) (ha : 0 ≤ a) (L : b.ListAt a c) :=
  (b.family ha h.adequate L).fields

variable {h : b.Radii c} {ha : 0 ≤ a} {L : b.ListAt a c}
  {g : Calibration r} {A : g.Amplitudes} {keep : ℕ → ℕ → Prop} {s : ℕ → ℕ}

/-- Uniform control of all successful signals, even for choices
of locations and replicas made along the retained sequence. -/
theorem signals (sq : Sequence A (h.fields ha L).ok keep s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ (v : Location F d a c (s j)) (z : Hole.Values (b.edge v))
      (n : ℕ) (u ℓ J : ℝ),
      Receipt h.M (F.Z.K.height (s j)) (dyadic (A.m (s j))) n u ℓ J →
      b.checked h.D v z (A.m (s j)) n J →
        |ℓ / signal (F.Z.K.height (s j)) n| < δ := by
  have h₀ := sq.small.const_mul (1 + h.M / 4)
  rw [mul_zero] at h₀
  filter_upwards [h₀.eventually (gt_mem_nhds hδ)] with j hj v z n u ℓ J p t
  rw [abs_of_nonneg (div_nonneg p.nonneg (signal_pos (F.one _) n).le)]
  exact (short (sq.scalar j) v z p t).trans_lt hj

end Frame.Budget

end
end SectionConjecture.LogBound.ScheduleFields
