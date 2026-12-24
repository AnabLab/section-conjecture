import SectionConjecture.LogBound.SeedEstimates.Chords
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Focus
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExternalRay

/-!
# The three sides for one phase pair

Use [M], §K3.6, `eq:K3-sides`, in the normalization of
`DiagramBounds.Study`. The condition uses only comparisons of
squared distances, so it also applies to the first moment
argument there.
-/

namespace SectionConjecture.LogBound.SeedEstimates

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

/-- Only upper bounds for the three squared lengths are needed.
In particular we need no bound on the second moment of the
displacement of the peak. -/
structure Sides (s : Study r) (δ : ℝ) (b : Study.Cast r) (θ : Torus) : Prop where
  radial : s.radial b θ ^ 2 ≤ s.amp b.n ^ 2 + δ
  origin : (dist (s.o b.n) (s.moved b.n θ) / uMac F.k b.n) ^ 2 ≤ s.amp b.n ^ 2 + δ
  peak : (dist (s.peak b θ) (s.moved b.n θ) / uMac F.k b.n) ^ 2 ≤ s.amp b.n ^ 2 + δ

/-- The relevant three fields of a score suffice. The second
side in [M], `eq:K3-sides`, is first compared to the actual
radial length, costing one more copy of the error. -/
theorem of_comparisons (h : 0 ≤ η)
    (hD : s.radial b θ ^ 2 - s.amp b.n ^ 2 ≤ η)
    (ho : (dist (s.o b.n) (s.moved b.n θ) / uMac F.k b.n) ^ 2 - s.amp b.n ^ 2 ≤ η)
    (hp : (dist (s.peak b θ) (s.moved b.n θ) / uMac F.k b.n) ^ 2 - s.radial b θ ^ 2 ≤ η) :
    Sides s (2 * η) b θ where
  radial := by linarith only [hD, h]
  origin := by linarith only [ho, h]
  peak := by linarith only [hp, hD]

/-- Upper bound in [M], `eq:K3-square`, at a chosen phase. The
right angle uses the external template. -/
theorem Sides.upper (h : Sides s δ b θ) (hR : s.MeshScale) :
    s.diag b.n θ ^ 2 ≤ 2 * s.amp b.n ^ 2 + 2 * δ := by
  have hr := hR.right b θ
  rw [dist_comm (s.peak b θ) (s.edge b.n)] at hr
  have hD := AnnularComparison.Rect.diag_sq (s.o b.n) (s.edge b.n) (s.peak b θ)
    (s.moved b.n θ) hr
  rw [s.diag_eq, div_pow]
  refine (div_le_div_of_nonneg_right hD (sq_nonneg _)).trans ?_
  rw [add_div, ← div_pow, ← div_pow]
  linarith only [h.origin, h.peak]

end
end SectionConjecture.LogBound.SeedEstimates
