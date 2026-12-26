import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The finite crossing term on the nodal face

After removing the residue, the primitive on the two branches has opposite
logarithmic signs. Its two values at the node agree. Integrating the difference
of two primitives along radial segments therefore compares their crossing
terms using only the restrictions of the form to the two branches.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Metric Set MeasureTheory

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {r : ℝ}
    {f Q : Y × ℂ × ℂ → ℂ} {A : Y × ℂ → ℂ}
    (hQ : DifferentiableOn ℂ Q (ball 0 r))
    (split : ∀ z ∈ ball (0 : Y × ℂ × ℂ) r,
      f z = A (z.1, z.2.1 * z.2.2) + fderiv ℂ Q z (0, z.2.1, -z.2.2))
    {p p' : Y} {a b : ℂ}

omit [NormedSpace ℂ Y] in
private lemma mem_u (hp : ‖p‖ < r) (ha : ‖a‖ < r) :
    (p, a, (0 : ℂ)) ∈ ball (0 : Y × ℂ × ℂ) r := by
  simp [Prod.norm_def, hp, ha]

omit [NormedSpace ℂ Y] in
private lemma mem_v (hp : ‖p‖ < r) (hb : ‖b‖ < r) :
    (p, (0 : ℂ), b) ∈ ball (0 : Y × ℂ × ℂ) r := by
  simp [Prod.norm_def, hp, hb]

include split in
/-- At the node the logarithmic coefficient is the value of the numerator. -/
theorem collar_residue (hp : ‖p‖ < r) : A (p, 0) = f (p, 0, 0) := by
  have h0 : ‖(0 : ℂ)‖ < r := by simpa using (norm_nonneg p).trans_lt hp
  have hv : ((0, 0, 0) : Y × ℂ × ℂ) = 0 := rfl
  simpa only [mul_zero, neg_zero, hv, map_zero, add_zero] using (split _ (mem_u hp h0)).symm

include hQ split in
/-- On the first branch the regular part of the differential is
the derivative of the primitive in the coordinate u. -/
theorem collar_deriv_u (hp : ‖p‖ < r) (ha : ‖a‖ < r) (hne : a ≠ 0) :
    HasDerivAt (fun u : ℂ => Q (p, u, 0)) ((f (p, a, 0) - A (p, 0)) / a) a := by
  have hpath : HasDerivAt (fun u : ℂ => (p, u, (0 : ℂ))) (0, 1, 0) a :=
    (hasDerivAt_const a p).prodMk ((hasDerivAt_id a).prodMk (hasDerivAt_const a 0))
  have hz := mem_u hp ha
  have e : (f (p, a, 0) - A (p, 0)) / a = fderiv ℂ Q (p, a, 0) (0, 1, 0) := by
    apply (div_eq_iff hne).mpr
    have hv : a • ((0, 1, 0) : Y × ℂ × ℂ) = (0, a, 0) := by
      simp [Prod.smul_mk]
    rw [mul_comm, ← smul_eq_mul, ← map_smul, hv]
    simpa using sub_eq_of_eq_add' (split _ hz)
  rw [e]
  exact (hQ.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt a hpath

include hQ split in
/-- The coordinate v on the second branch reverses the logarithmic sign. -/
theorem collar_deriv_v (hp : ‖p‖ < r) (hb : ‖b‖ < r) (hne : b ≠ 0) :
    HasDerivAt (fun v : ℂ => Q (p, 0, v)) ((A (p, 0) - f (p, 0, b)) / b) b := by
  have hpath : HasDerivAt (fun v : ℂ => (p, (0 : ℂ), v)) (0, 0, 1) b :=
    (hasDerivAt_const b p).prodMk ((hasDerivAt_const b 0).prodMk (hasDerivAt_id b))
  have hz := mem_v hp hb
  have e : (A (p, 0) - f (p, 0, b)) / b = fderiv ℂ Q (p, 0, b) (0, 0, 1) := by
    apply (div_eq_iff hne).mpr
    have hv : b • ((0, 0, 1) : Y × ℂ × ℂ) = (0, 0, b) := by
      simp [Prod.smul_mk]
    rw [mul_comm, ← smul_eq_mul, ← map_smul, hv, ← neg_inj, neg_sub, ← map_neg]
    simpa using sub_eq_of_eq_add' (split _ hz)
  rw [e]
  exact (hQ.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt b hpath

private lemma radial_eq {F : ℂ → ℂ} (hc : ContinuousOn F (ball 0 r))
    (hd : ∀ z, ‖z‖ < r → z ≠ 0 → HasDerivAt F 0 z) (ha : ‖a‖ < r) :
    F a = F 0 := by
  by_cases hz : a = 0
  · rw [hz]
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(t : ℂ) * a‖ < r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg a) ht.2).trans_lt ha
  have hcont : ContinuousOn (fun t : ℝ => F ((t : ℂ) * a)) (Icc 0 1) :=
    hc.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      (fun t ht => mem_ball_zero_iff.mpr (hnorm t ht))
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => F ((s : ℂ) * a)) 0 t := by
    have hn : (t : ℂ) * a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') hz
    have h := hd _ (hnorm _ (Ioo_subset_Icc_self ht)) hn
    simpa using (h.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const a)).comp_ofReal
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder
    (intervalIntegrable_const (c := (0 : ℂ)))
  simpa [sub_eq_zero] using e.symm

include hQ split in
/-- The difference of the endpoint values depends only on the two axis restrictions. -/
theorem collar_crossing_eq (hp : ‖p‖ < r) (hp' : ‖p'‖ < r)
    (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (hu : ∀ u : ℂ, ‖u‖ < r → f (p, u, 0) = f (p', u, 0))
    (hv : ∀ v : ℂ, ‖v‖ < r → f (p, 0, v) = f (p', 0, v)) :
    Q (p, 0, b) - Q (p, a, 0) = Q (p', 0, b) - Q (p', a, 0) := by
  have hA : A (p, 0) = A (p', 0) := by
    rw [collar_residue split hp, collar_residue split hp']
    exact hu 0 (by simpa using (norm_nonneg p).trans_lt hp)
  have cu {y : Y} (hy : ‖y‖ < r) :
      ContinuousOn (fun u : ℂ => Q (y, u, 0)) (ball 0 r) :=
    hQ.continuousOn.comp (f := fun u : ℂ => (y, u, (0 : ℂ))) (by fun_prop)
      (fun _ h => mem_u hy (mem_ball_zero_iff.mp h))
  have cv {y : Y} (hy : ‖y‖ < r) :
      ContinuousOn (fun v : ℂ => Q (y, 0, v)) (ball 0 r) :=
    hQ.continuousOn.comp (f := fun v : ℂ => (y, (0 : ℂ), v)) (by fun_prop)
      (fun _ h => mem_v hy (mem_ball_zero_iff.mp h))
  have eu := radial_eq ((cu hp).sub (cu hp')) (fun u h hn => by
    simpa only [hu u h, hA, sub_self] using
      (collar_deriv_u hQ split hp h hn).sub (collar_deriv_u hQ split hp' h hn)) ha
  have ev := radial_eq ((cv hp).sub (cv hp')) (fun v h hn => by
    simpa only [hv v h, hA, sub_self] using
      (collar_deriv_v hQ split hp h hn).sub (collar_deriv_v hQ split hp' h hn)) hb
  rw [← sub_eq_zero, sub_sub_sub_comm]
  exact sub_eq_zero.mpr (ev.trans eu.symm)

include hQ split in
/-- For zero residue even different choices of the finite logarithmic constant
in the two smoothing directions give the same regularized crossing. -/
theorem zero_residue_crossing_eq (hp : ‖p‖ < r) (hp' : ‖p'‖ < r)
    (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (hu : ∀ u : ℂ, ‖u‖ < r → f (p, u, 0) = f (p', u, 0))
    (hv : ∀ v : ℂ, ‖v‖ < r → f (p, 0, v) = f (p', 0, v))
    (h0 : f (p, 0, 0) = 0) (L L' : ℂ) :
    L * A (p, 0) + Q (p, 0, b) - Q (p, a, 0) =
      L' * A (p', 0) + Q (p', 0, b) - Q (p', a, 0) := by
  have h0' : f (p', 0, 0) = 0 := (hu 0 (by simpa using (norm_nonneg p).trans_lt hp)).symm.trans h0
  rw [collar_residue split hp, collar_residue split hp', h0, h0', mul_zero, mul_zero,
    zero_add, zero_add]
  exact collar_crossing_eq hQ split hp hp' ha hb hu hv

end SectionConjecture.LogBound.PlaneAnchor.Node
