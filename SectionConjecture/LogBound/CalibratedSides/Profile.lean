import SectionConjecture.LogBound.CalibratedSides.Amplitude
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Balance

/-!
# The radial profile of one seed

Section 21 and [M, K.3]. Use the two endpoint payouts
before testing the individual rectangular motions.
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

omit [Digit] [OriginalSpaceLaws] [Arena.Facts] in
/-- The conversion is valid when either radius vanishes. -/
theorem distance {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h : |x ^ 2 - y ^ 2| ≤ t ^ 2) : |x - y| ≤ t := by
  apply le_of_sq_le_sq _ ht
  rw [sq_abs]
  rcases le_total x y with hh | hh
  · nlinarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_left hh hx]
  · nlinarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_left hh hy]

/-- The payout is needed only for the designation of the
high part, with the actual partition of the study. -/
theorem profile (hk : 1 < F.k) (hl : 0 ≤ s.J) (hh : s.J' = s.J + T.width)
    (he : 0 < ε) {x : F.A s.X}
    {σ : Equiv.Perm s.X} (hs : s.seed θ = run σ.symm (debut r.G T s.J x))
    (h : Payout T x (width s.H) e)
    (he' : T.width * (2 * s.J + T.width) * e ≤ (ε/2) ^ 2 * Real.log F.k)
    [PeriodBounds.Alphabet s.L] [PeriodBounds.Alphabet s.H] :
    |dist (s.seed θ) (r.G.tile s.X 0) -
      dist (r.G.bilevel s.partition s.J s.J') (r.G.tile s.X 0)| ≤
      ε/2 * √(Real.log F.k) := by
  apply distance dist_nonneg dist_nonneg (by positivity)
  rw [mul_pow, Real.sq_sqrt (Real.log_pos hk).le, hs, hh,
    bilevel_score r.G s.partition hl (add_nonneg hl T.width_nonneg) le_rfl,
    sub_zero, sub_zero]
  have ho : dist (run σ.symm (debut r.G T s.J x)) (r.G.tile s.X 0) =
      dist (debut r.G T s.J x) (r.G.tile s.X 0) := by
    rw [← dist_run σ.symm (debut r.G T s.J x) (r.G.tile s.X 0), r.G.run_tile _ le_rfl]
  rw [ho]
  have p := h.debut_zero r.G hl
  rw [widths s, add_sub_cancel_right] at p
  exact p.trans he'

end
end SectionConjecture.LogBound.CalibratedSides
