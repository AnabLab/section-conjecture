import SectionConjecture.LogBound.SeedEstimates.Program
import SectionConjecture.LogBound.SeedEstimates.SampledFlags

/-!
# The circle error on the calibrated registers

Proof-SeedSquare §4. The reset of the seating plan is common to the
ideal and actual assignments. Its extra anchors have zero error.
Measuring a seed after the depth shift and the recording in the
calibration preserves the distance on the capped inputs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.Program.Calibration

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport
open scoped Grid Alphabet

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε : ℝ} {v : Program k η J ε}
    {a : ThermalData k} {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {song : Spin → BlockStates v.ι v.R a.c.fuel.A}

/-- Compare the sampled page with a capped ideal assignment by testing
the actual seeds of the calibrated studies, for any prescribed angle.
This also works for a subquotient of the full source. -/
theorem dist_seed (h : v.Calibration a I song) (θ : Spin)
    {δ : ℝ} (still : (song θ).Still v.temp.width δ)
    (x : BlockStates v.ι v.R a.c.fuel.A)
    (caps : ∀ b r g, Caps 0 v.temp.width (x b r g)) :
    dist (v.m.sample v.temp.width x) (v.m.sample v.temp.width (song θ)) ^ 2 ≤
      ∑ z : v.B × Fin v.N, dist (thaw I.G J (v.p.light v.ι z x))
        ((register v.ℓ v.place v.gates I song J v.temp.width z).seed θ) ^ 2 := by
  obtain ⟨e, reset⟩ := h.ready.reset
  unfold SampleProduct.sample DigitWindows.Pattern.eval
  refine (pow_le_pow_left₀ dist_nonneg
    ((Arena.dist_gradeQ ..).trans (Arena.dist_gradeK ..)) 2).trans ?_
  rw [reset, reset, dist_run]
  unfold Sources.emit
  let : Fintype (v.p.src v.ι).J := inferInstanceAs (Fintype (Seats v.B v.N))
  rw [sq_packPi]
  erw [Fintype.sum_sum_type (α₁ := v.B × Fin v.N) (α₂ := Bool × Fin v.N)]
  refine le_of_eq (Eq.trans ?_ (add_zero _))
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun z _ => ?_) (Finset.sum_eq_zero fun z _ => ?_)
  · change dist (run (Equiv.refl (v.p.M v.ι z)) (v.p.light v.ι z x))
        (run (Equiv.refl (v.p.M v.ι z)) (v.p.light v.ι z (song θ))) ^ 2 =
      dist (thaw I.G J (v.p.light v.ι z x)) (thaw I.G J (v.p.light v.ι z (song θ))) ^ 2
    rw [dist_run, dist_thaw I.G h.pos (caps ..) (still _ _ _).caps]
  · exact (congrArg (· ^ 2) (dist_self _)).trans (by norm_num)

end
end SectionConjecture.LogBound.SeedEstimates.Program.Calibration
