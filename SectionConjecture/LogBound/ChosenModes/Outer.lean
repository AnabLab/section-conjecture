import SectionConjecture.LogBound.ChosenModes.Scalar

/-!
# Calibration before passing to a retained subsequence

Section 23.8 and [M, K.3.6]. The index used for calibration
can be common to all comparisons at the selected scale.
-/

namespace SectionConjecture.LogBound.ChosenModes

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec
open HodgeBounds HodgeBounds.ShearCalibration HodgeBounds.AnnularComparison
open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude
open JointInputs CalibratedSides

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {w : Survey} {r : w.Schedule} {N d : ℕ}
  (P : RegionData r N d) (p : ℕ → Demand)

/-- The same mode also works on the outer ultrafilter before
one considers any sequence. This gives the rates for the
construction of the finite tables and lift measurements. -/
theorem outer (A : P.fields.E.calibration.Amplitudes)
    (hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := r) (impose P p).fields.ok i (A.m i))
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in P.fields.L.toFilter,
      Balance (P.q.Z.fuel i) (p j).T (p j).L (p j).D (p j).R ε δ (dyadic (A.m i)) := by
  obtain ⟨δ, hd, hl⟩ := (rates p j).applies ε he
  have hg : Tendsto A.m P.fields.L.toFilter atTop := A.grows
  have hs : Tendsto (fun i => dyadic (A.m i)) P.fields.L.toFilter (𝓝 0) := A.small
  have hk : Tendsto (fun i => (P.q.Z.fuel i).k) P.fields.L.toFilter atTop := P.q.Z.grows
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hu, hg.eventually_ge_atTop j, hs.eventually (ge_mem_nhds hd),
    hk.eventually hl] with i hi hm hv hb
  have hp : 0 < dyadic (A.m i) := by unfold dyadic; positivity
  have hw := (hi.1 _ le_rfl).1.2 j hm
  intro X Y iX iY gX gY
  exact @hb (P.q.Z.fuel i) _ _ _ rfl _ hp hv
    (hw.trans (mul_le_mul_of_nonneg_right hv hp.le)) X Y iX iY gX gY

end
end SectionConjecture.LogBound.ChosenModes
