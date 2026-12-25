import SectionConjecture.LogBound.CalibratedSides.Peak

/-!
# From the pinned rectangular test to the three side estimates

Section 21 and [M, K.3]. Each phase can have its own
threshold in the one season used by the seed.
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

open AnnularComparison

variable {ε : ℝ} {g : AverageRule F η s.X s.X}

/-- The origin estimate can require a smaller tolerance than
the conclusion. Register and matrix agreement refer to this
replica and the actual motion of the study. -/
structure Gate (s : Study r) (n : ℕ) (θ : Torus) (ε δ : ℝ)
    {η : ℝ} (g : AverageRule F η s.X s.X) : Prop where
  mode : s.mode n = F.mode η n
  flat : (s.action n θ).Flat
  matrix : ∀ᶠ i in F.b.U, HEq ((s.action n θ).mat i) (g n i).val
  base : dist (hallO F.C _) (run ((s.action n θ).toAdmissibleGate flat) (hallO F.C _))
    ≤ min ε δ * uMac F.k n

/-- Turn the two clauses of the rectangular test into a
displacement estimate for the actual cast. -/
theorem Gate.steady (h : Gate s b.n θ ε δ g) (hk : 1 < F.k)
    (hc : Still ε δ g (s.value b θ) (F.stepRead b.n s.partition s.J s.J')) :
    s.Steady ε b θ := by
  have hp := uMac_pos hk b.n
  refine ⟨?_, (s.action b.n θ).toAdmissibleGate h.flat, rfl, edge h.flat, ?_, ?_⟩
  · rw [Study.radial, Study.amp, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hc.profile
  · rw [origin]
    exact h.base.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le)
  · exact peak hc h.mode _ h.matrix
      (h.base.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le))

/-- The calibration can be phase by phase. This is precisely
the order of quantifiers needed before choosing the finite net
in the disk argument. -/
theorem calibrated (hk : 1 < F.k) (he : 0 ≤ ε) (h1 : ε ≤ 1)
    (ha : ∀ᶠ b in r.season.L, s.amp b.n ≤ A)
    (hg : ∀ᶠ b in r.season.L, Gate s b.n θ ε δ g)
    (hc : CalibrationTest r ε δ g (s.seed θ)
      (fun n => F.stepRead n s.partition s.J s.J')) :
    ∀ᶠ b in r.season.L, SeedEstimates.Sides s (4 * (A + 1) * ε) b θ := by
  filter_upwards [ha, hg, hc] with b hb hm hr
  exact steady hk he h1 hb (hm.steady hk hr)

end
end SectionConjecture.LogBound.CalibratedSides
