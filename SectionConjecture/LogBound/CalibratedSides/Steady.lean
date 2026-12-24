import SectionConjecture.LogBound.SeedEstimates.Sides

/-!
# Three squared lengths from the pinned displacement estimate

Section 21, (21.1), [M, K.3]. We use
the two fields of the pinned Study.Steady condition.
-/

namespace SectionConjecture.LogBound.CalibratedSides

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation CAT HodgeBounds HodgeBounds.DiagramBounds
open Filter MeasureTheory
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r}
    {b : Study.Cast r} {θ : Torus} {A η δ : ℝ}


open SeedEstimates

omit [Digit] [OriginalSpaceLaws] in
/-- The radial loss and the displacement loss can each occur
once on the path to the peak. Budget for both before squaring. -/
theorem side {x a ε : ℝ} (hx : 0 ≤ x) (ha : a ≤ A)
    (he : 0 ≤ ε) (h1 : ε ≤ 1) (h : x ≤ a + 2 * ε) :
    x ^ 2 ≤ a ^ 2 + 4 * (A + 1) * ε := by
  calc
    _ ≤ (a + 2 * ε) ^ 2 := pow_le_pow_left₀ hx h 2
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right ha he,
      mul_le_mul_of_nonneg_right h1 he]

/-- Convert the displacement in a calibration test to an upper
bound for the corresponding shifted side in macro units. -/
theorem moved {ε : ℝ} (hk : 1 < F.k) (U : AdmissibleGate (s.lab b.n) (s.lab b.n))
    (x : AuxiliaryCompletion F.C F.Bin (s.lab b.n))
    (hm : s.moved b.n θ = run U (s.edge b.n))
    (hx : dist x (run U x) ≤ ε * uMac F.k b.n) :
    dist x (s.moved b.n θ) / uMac F.k b.n ≤
      dist x (s.edge b.n) / uMac F.k b.n + ε := by
  have hp := uMac_pos hk b.n
  rw [hm, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  refine le_trans (dist_triangle _ (run U x) _) ?_
  rw [dist_run, add_comm]
  exact add_le_add le_rfl hx

/-- [M, K.3], the three bounds in `eq:K3-sides`. The stronger
displacement estimate in the pinned Lean test gives them without
assuming a squared-distance score. -/
theorem steady {ε : ℝ} (hk : 1 < F.k) (he : 0 ≤ ε) (h1 : ε ≤ 1)
    (ha : s.amp b.n ≤ A) (h : s.Steady ε b θ) :
    Sides s (4 * (A + 1) * ε) b θ := by
  obtain ⟨U, _, hm, ho, hp⟩ := h.action
  have hr := (abs_le.mp h.profile).2
  have l := (uMac_pos hk b.n).le
  have eo := moved hk U _ hm ho
  have ep := moved hk U _ hm hp
  rw [← s.amp_eq] at eo
  rw [← s.radial_eq] at ep
  refine ⟨side ?_ ha he h1 ?_, side (div_nonneg dist_nonneg l) ha he h1 ?_,
    side (div_nonneg dist_nonneg l) ha he h1 ?_⟩
  · rw [s.radial_eq]
    exact div_nonneg dist_nonneg l
  · linarith only [he, hr]
  · linarith only [he, eo]
  · linarith only [hr, ep]

end
end SectionConjecture.LogBound.CalibratedSides
