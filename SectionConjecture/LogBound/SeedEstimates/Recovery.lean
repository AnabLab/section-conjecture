import SectionConjecture.LogBound.SeedEstimates.Sides

/-!
# Recovering a seed by a short chord

[M], §K3.6. Use the actual side estimates on a fixed net before
bounding the mean absolute deficit.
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

omit [Digit] [OriginalSpaceLaws] in
private theorem account {x p o d a : ℝ} (t : unitInterval) (hδ : 0 ≤ δ)
    (hx : x ^ 2 ≤ a ^ 2 + δ) (hp : p ^ 2 ≤ a ^ 2 + δ) (ho : o ^ 2 ≤ a ^ 2 + δ) :
    (t : ℝ) * x ^ 2 + (1 - (t : ℝ)) * p ^ 2 +
      (1 - (t : ℝ)) ^ 2 * o ^ 2 - (1 - (t : ℝ)) * d ^ 2 ≤
        ((t : ℝ) * a) ^ 2 + |2 * a ^ 2 - d ^ 2| + 2 * δ := by
  have ht := t.2.1
  have hu := unitInterval.one_minus_nonneg t
  have hu' : (1 - (t : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ hu (by linarith)
  have hg : (1 - (t : ℝ)) * (2 * a ^ 2 - d ^ 2) ≤ |2 * a ^ 2 - d ^ 2| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hu).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  linear_combination (t : ℝ) * hx + (1 - (t : ℝ)) * hp + (1 - (t : ℝ)) ^ 2 * ho +
    δ * hu' + hg

/-- The approximation is simultaneous in all positive times.
The ideal error contributes the square of the shortened length
and the remaining error is bounded by the absolute deficit
and the errors on the prescribed sides. -/
theorem Sides.recover (h : Sides s δ b θ) (hδ : 0 ≤ δ)
    (hJ : 0 ≤ s.J) (hJ' : 0 ≤ s.J') (t : unitInterval) (ht : 0 < (t : ℝ)) :
    s.fee b θ t ^ 2 ≤ ((t : ℝ) * s.amp b.n) ^ 2 +
      |gap (s.amp b.n) (s.diag b.n) θ| + 2 * δ := by
  have hv := two_chords (s.o b.n) (s.peak b θ) (s.edge b.n) (s.moved b.n θ)
    (s.throw b.n t) t (s.shorten b.n hJ hJ' t ht) (s.throw_sq b θ t)
  refine le_trans ?_ (account (d := s.diag b.n θ) t hδ h.radial h.peak h.origin)
  rw [Study.fee, s.recoup_eq, s.radial_eq, s.diag_eq]
  simpa only [div_pow, add_div, sub_div, mul_div_assoc] using
    div_le_div_of_nonneg_right hv (sq_nonneg (uMac F.k b.n))

end
end SectionConjecture.LogBound.SeedEstimates
