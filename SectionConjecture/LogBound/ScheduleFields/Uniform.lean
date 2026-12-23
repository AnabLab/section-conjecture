import SectionConjecture.LogBound.ScheduleFields.Lists

/-!
# One amplitude for every location on this grid

Appendix A, Proposition A.1 (`prop:ucal`) and erratum A-1,
steps 1–4. Lift the arithmetic mode to arbitrary chart
locations. The finite list and a second family of locations
may be different. The estimates hold for both at once.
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

open Amplitude

variable {F : Frame r N} {b : F.Budget d} {a c D : ℝ}
  {ha : 0 ≤ a} {hD : Hole.Adequate (max c b.C) D} {L : b.ListAt a c}
  {g : Calibration r} {A : g.Amplitudes} {keep : ℕ → ℕ → Prop} {s : ℕ → ℕ}

/-- Excess from a single restriction in raw units, including
the amplitude cost of transport. -/
def loss (b : F.Budget d) (D : ℝ) {i : ℕ} (n : ℕ) (v : Location F d a c i)
    (z : Hole.Values (b.edge v)) :=
  (z.field D (F.Z.K.height i)).error (F.Z.K.height i) / dyadic n + dyadic n

/-- A usable mode bounds the transport cost of **every**
possible location at that scale by twice its amplitude. -/
theorem usable {i n : ℕ}
    (h : Calibration.Usable (r := r) (b.family ha hD L).fields.ok i n)
    (v : Location F d a c i) (z : Hole.Values (b.edge v)) :
    b.loss D n v z ≤ 2 * dyadic n := by
  unfold loss
  rw [F.height]
  exact ((h.1 _ le_rfl).2 _ z (b.bounds v))

/-- Uniformity at varying replica and label on any retained
sequence. No subsequence is used to change the amplitude. -/
theorem uniform (h : Sequence A (b.family ha hD L).fields.ok keep s) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ (v : Location F d a c (s j)) (z : Hole.Values (b.edge v)),
      b.loss D (A.m (s j)) v z ≤ δ := by
  have e := h.small.const_mul 2
  rw [mul_zero] at e
  filter_upwards [e.eventually (ge_mem_nhds hδ)] with j hj v z
  exact (usable (h.scalar j) v z).trans hj

/-- The original scalar conditions hold on the very same
sequence as the uniform field estimates. -/
theorem scalar (h : Sequence A (b.family ha hD L).fields.ok keep s) :
    Sequence A L.ok keep s :=
  Hole.restrict h

end Frame.Budget

end
end SectionConjecture.LogBound.ScheduleFields
