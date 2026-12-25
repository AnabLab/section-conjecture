import SectionConjecture.LogBound.CalibratedSides.Rates

/-!
# One dyadic choice for a countable list of calibration tests

Section 23.8 and addendum Proposition 16. The thresholds
from the pinned balance theorem fit into the original list of
scalar requirements.
-/

namespace SectionConjecture.LogBound.CalibratedSides

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec
open HodgeBounds HodgeBounds.ShearCalibration HodgeBounds.AnnularComparison
open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}
  {F : Frame r N} {b : F.Budget d} {a c : ℝ}
  {p : ℕ → Demand} (v : ∀ j, Toll (p j)) (q : b.ListAt a c)

/-- Append the first n rate requirements at level n. The
location family and its field values are unchanged. -/
def append : b.ListAt a c where
  Γ := q.Γ
  finite := q.finite
  loc := q.loc
  values := q.values
  ok i n := q.ok i n ∧ ∀ j ≤ n,
    (v j).rate (F.Z.K.height i) ≤ dyadic n * dyadic n
  fixed n := by
    have hp : 0 < dyadic n := by unfold dyadic; positivity
    have h : ∀ j : Fin (n+1), ∀ᶠ i in F.Z.U,
        (v j).rate (F.Z.K.height i) ≤ dyadic n * dyadic n :=
      fun j => ((v j).small.comp F.Z.grows).eventually (ge_mem_nhds (mul_pos hp hp))
    filter_upwards [q.fixed n, eventually_all.mpr h] with i hi he
    exact ⟨hi, fun j hj => he ⟨j, Nat.lt_succ_of_le hj⟩⟩

variable {g : Calibration r} {A : g.Amplitudes} {keep : ℕ → ℕ → Prop} {s : ℕ → ℕ}
  {v q}

/-- The scalar tests added earlier are still available at every
lower level of the retained amplitude. -/
theorem original (h : Sequence A (append v q).ok keep s) :
    Sequence A q.ok keep s := by
  refine ⟨h.mono, h.ready, fun i => ?_, h.retained⟩
  exact ⟨fun n hn => ((h.scalar i).1 n hn).1, (h.scalar i).2⟩

/-- The height tends to infinity on the actual subsequence,
which need not be large in the thermal ultrafilter. -/
theorem large (F : Frame r N) (hs : StrictMono s) :
    Tendsto (fun j => (F.Z.fuel (s j)).k) atTop atTop := by
  have h : Tendsto (fun j => r.scale (s j) ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_self_pow (by decide : 2 ≠ 0) (r.scale (s j)))
      (r.strictMono.tendsto_atTop.comp hs.tendsto_atTop)
  exact (tendsto_natCast_atTop_atTop.comp h).congr fun j => (F.height (s j)).symm

/-- For each fixed entry, one positive threshold works at
every sufficiently late scale of every retained sequence. The
amplitude was already chosen before the requested accuracy. -/
theorem apply_rate (h : Sequence A (append v q).ok keep s)
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in atTop, Balance (F.Z.fuel (s i)) (p j).T (p j).L
      (p j).D (p j).R ε δ (dyadic (A.m (s i))) := by
  obtain ⟨δ, hd, hl⟩ := (v j).applies ε he
  refine ⟨δ, hd, ?_⟩
  filter_upwards [eventually_ge_atTop j, h.small.eventually (ge_mem_nhds hd),
    (large F h.mono).eventually hl] with i hi hu hb
  have hp : 0 < dyadic (A.m (s i)) := by unfold dyadic; positivity
  have hw := ((h.scalar i).1 _ le_rfl).2 j (hi.trans (h.ready i).1)
  intro X Y iX iY gX gY
  exact @hb (F.Z.fuel (s i)) _ _ _ rfl _ hp hu (hw.trans (mul_le_mul_of_nonneg_right hu hp.le))
    X Y iX iY gX gY

end
end SectionConjecture.LogBound.CalibratedSides
