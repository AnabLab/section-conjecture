import SectionConjecture.LogBound.Trace.Law
import OAI.NumberTheory.Transcendence.VolumeComparison.Tint

/-!
# From the root circles to the real trace angles

Theorem 22.3 and Lemma 22.4. The angular factor is the
normalized cube in radians, including when a presentation
uses powers of the original roots.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open MeasureTheory Filter Set Trace
open OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.Analysis.Harmonic Real
open scoped ENNReal OAI.Analysis.Harmonic

local instance period_pos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local notation "periodCircle" => AddCircle.homeomorphCircle Real.two_pi_pos.ne'

/-- Use the fundamental interval with the right endpoint
included. The trace law is unchanged at the endpoints. -/
def angle (z : Circle) : ℝ :=
  (AddCircle.equivIoc (2 * π) 0 ((periodCircle).symm z)).val

/-- The original point of the root circle is recovered exactly. -/
theorem exp_angle (z : Circle) : Circle.exp (angle z) = z := by
  have h : (angle z : AddCircle (2 * π)) = (periodCircle).symm z := AddCircle.coe_equivIoc
  calc
    _ = periodCircle (angle z : AddCircle (2 * π)) := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
        div_self Real.two_pi_pos.ne', one_mul]
    _ = z := by rw [h, Homeomorph.apply_symm_apply]

/-- Normalized Lebesgue measure on the full angular interval. -/
def interval : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Icc (0 : ℝ) (2 * π))

/-- Take the representative of the Haar-distributed root circle. -/
theorem angle_law : MeasurePreserving angle circleMeasure interval := by
  have h : MeasurePreserving periodCircle AddCircle.haarAddCircle circleMeasure :=
    ⟨(periodCircle).continuous.measurable, rfl⟩
  have hi := (measurePreserving_subtype_coe measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (2 * π) (a := 0))
  have hs := hi.smul_measure (ENNReal.ofReal (2 * π))⁻¹
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul, ENNReal.inv_mul_cancel
    (by positivity) ENNReal.ofReal_ne_top, one_smul] at hs
  have hi' : interval = (ENNReal.ofReal (2 * π))⁻¹ • (volume : Measure ℝ).restrict
      (Ioc 0 (0 + 2 * π)) := by rw [zero_add, restrict_Ioc_eq_restrict_Icc]; rfl
  rw [hi']
  exact hs.comp (MeasurePreserving.symm (periodCircle).toMeasurableEquiv h)

/-- The real representatives have unit mass. -/
instance interval_prob : IsProbabilityMeasure interval := by
  rw [← angle_law.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff angle_law.measurable.aemeasurable).mpr inferInstance

/-- The angular law in Theorem 22.3 is precisely the product of
the laws of these representatives. -/
theorem angular_pi (g : ℕ) :
    Measure.pi (fun _ : Fin g => interval) = Trace.angular g := by
  apply Measure.pi_eq
  intro s hs
  rw [Trace.angular, ProbabilityTheory.cond, Measure.smul_apply,
    angles, Real.volume_Icc_pi]
  have hi : (volume : Measure (Fin g → ℝ)).restrict (Icc 0 (fun _ => 2 * π)) =
      Measure.pi (fun _ => (volume : Measure ℝ).restrict (Icc 0 (2 * π))) := by
    rw [← Set.pi_univ_Icc]
    exact Measure.restrict_pi_pi _ _
  rw [hi, Measure.pi_pi]
  simp only [interval, Measure.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.inv_pow]

/-- Read the perturbation in radians on the full angular cube. -/
theorem perturb (g : ℕ) :
    MeasurePreserving (fun z i => angle (z i)) (hue (Fin g)) (Trace.angular g) := by
  rw [← angular_pi]
  exact measurePreserving_pi _ _ fun _ => angle_law

end
end SectionConjecture.LogBound.TraceRows
