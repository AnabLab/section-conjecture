import SectionConjecture.LogBound.CalibratedSides.Loops
import SectionConjecture.LogBound.SeedEstimates.Nets

/-!
# From loop calibration to the recovery tests

Section 21, [M, K.3]. The paired loop calculation supplies
the upper side of the conditional diagram argument.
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

open HodgeBounds.ShearCalibration AnnularComparison

open Arena
variable [Arena.Facts] [AddCommGroup s.X] {T : Therm} {ε e : ℝ}

variable [AddCommGroup s.L] [AddCommGroup s.H]
  [PeriodBounds.Alphabet s.L] [PeriodBounds.Alphabet s.H]

variable {L : ℕ} {D R : ℝ}

open SeedEstimates
open scoped NNReal

/-- Pass directly from balance and paired loops to the
pointwise side tests. Repeated casts all use the same width
bound and the gate installed in the given study. -/
theorem upper (hk : 1 < F.k) (hl : 0 ≤ s.J) (hh : s.J' = s.J + T.width)
    (hr : s.J ≤ R) (hw : width s.X ≤ R * Real.log F.k)
    (ha : 0 ≤ A) (hm : max (s.J ^ 2) (s.J' ^ 2) * R ≤ A ^ 2)
    (he : 0 < ε) (hu : ε ≤ 1)
    (hb : Balance F T L D R (ε/5) δ η)
    {g : AverageRule F η s.X s.X} (p : Pair s θ T L D ε δ g)
    (hg : ∀ᶠ b in r.season.L, Gate s b.n θ ε δ g) :
    ∀ᶠ b in r.season.L, Sides s (4 * (A + 1) * ε) b θ := by
  have hh' : 0 ≤ s.J' := hh.symm ▸ add_nonneg hl T.width_nonneg
  refine calibrated hk he.le hu ?_ hg (ring hk he hl hh hr hw hb p)
  exact .of_forall fun b => bound hk hl hh' hw ha hm b.n

/-- Charge for one phase net, followed by the conditional
diagonal comparison on each slice of the two-torus. The
calibration and the motion can be realized phase by phase. -/
theorem tests {K : ℝ≥0} {ρ cost : ℝ}
    (hk : 1 < F.k) (hl : 0 ≤ s.J) (hh : s.J' = s.J + T.width)
    (hr : s.J ≤ R) (hw : width s.X ≤ R * Real.log F.k)
    (ha : 0 ≤ A) (hm : max (s.J ^ 2) (s.J' ^ 2) * R ≤ A ^ 2)
    (he : 0 < ε) (hu : ε ≤ 1)
    (hb : Balance F T L D R (ε/5) δ η)
    (hp : ∀ θ, ∃ g : AverageRule F η s.X s.X, Nonempty (Pair s θ T L D ε δ g) ∧
      ∀ᶠ b in r.season.L, Gate s b.n θ ε δ g)
    (hρ : 0 < ρ)
    (ht : 3 * ((6 + 5 * K) * (2 * (4 * (A + 1) * ε))) ≤ cost ^ 2)
    (hc : ∀ᶠ b in r.season.L, Resolution s b ρ (2 * (4 * (A + 1) * ε)) ∧
      Lower s b K (2 * (4 * (A + 1) * ε))) :
    Tests s r.season.L A cost := by
  have hh' : 0 ≤ s.J' := hh.symm ▸ add_nonneg hl T.width_nonneg
  refine ⟨hl, hh', .of_forall fun b => bound hk hl hh' hw ha hm b.n,
    4 * (A + 1) * ε, ρ, K, by positivity, hρ, ht, hc, ?_⟩
  intro θ
  obtain ⟨g, ⟨p⟩, hg⟩ := hp θ
  exact upper hk hl hh hr hw ha hm he hu hb p hg

end
end SectionConjecture.LogBound.CalibratedSides
