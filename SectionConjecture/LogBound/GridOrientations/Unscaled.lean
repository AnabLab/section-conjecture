import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Restrictions

/-!
# Uniform bounds before normalization

[A, §E.8]. Collect the pointwise estimates in the form
required by FullBand/Restrictions.lean.
-/

namespace SectionConjecture.LogBound.GridOrientations

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open StateSpace Schanuel.Circuit
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds

/-- Charges, restriction comparisons and localization bounds.
The same bond works for the original state and both slices, for
every arena, by adding the two bounds at scale one. -/
theorem unscaled [Digit] (t : Therm) (I : Type) [Fintype I] [DecidableEq I] :
    FullBand.Unscaled t I where
  maxwell_charge mx loc := by
    refine ⟨mx.neg, ?_⟩
    rw [← mx.D_self loc]
    exact (ENNReal.ofReal_toReal (Ds_lt_top le_rfl loc loc).ne).symm
  to_real_maxwell mx := mx.real
  finite_D hx hy _ hs := by
    refine ⟨(Ds_lt_top hs hx hy).ne, (Ds_lt_top hs (localized_act hx ?_) hy).ne⟩
    simp [Matrix.det_neg]
  uniform_comparisons x y J := by
    refine ⟨restrict_neg_one x J, ?_, ?_⟩
    · rw [restrict_neg_one]
      exact FullBand.Verify.neg_defect (x.restrict J) (y.restrict J)
    · have h := D_restrict_le 0 x y J
      rw [neg_zero, Arena.shift_zero] at h
      exact h
  radial_width n := width_radial n
  near_step a := by
    obtain ⟨K, hk⟩ := UniformTailLaw.tail_bounds (ι := I) t.width a
    refine ⟨K, ?_⟩
    intro A _ _ j x hx
    have h := (hk (t := t) le_rfl (x := x) (j := j)).2 hx.low hx.high
    refine ⟨h, fun J => le_trans ?_ h⟩
    rw [← AmbientSpace.restrict_step]
    exact AmbientSpace.dist_restrict _ x.lives (AmbientSpace.step_lives _)
  located a := by
    obtain ⟨b, hb⟩ := tails_close (ι := I) a 0
    obtain ⟨c, hc⟩ := slice_rate (ι := I) t.width b
    refine ⟨b + c, ?_⟩
    intro A _ _ x hx
    have h := hb (S := 1) (j := 0) (k := 0) (by simp) (by simp) hx.low hx.high
    refine ⟨h.mono (b.add_left c), ?_⟩
    intro s
    obtain ⟨lo, hi, -⟩ := hc (t := t) le_rfl s h
    exact ⟨lo.mono (b.add_right c), hi.mono (b.add_right c)⟩

end
end SectionConjecture.LogBound.GridOrientations
