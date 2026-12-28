import SectionConjecture.LogBound.TraceCharts.ReceiverPointPath
import Mathlib.Analysis.Convex.PathConnected

/-!
# The actual and ideal points on a single receiver path

The first half goes from the arithmetic centre to the held reading.
The second half joins that reading to the ideal input. Only this second
half needs the stronger error bound. The Taylor inverse is evaluated
on the entire chart ring, including sections outside the finite tests.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open LocalSplitting Receiver MovingGates Specialize ArcGates
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open Real (exp)
open scoped Classical

variable {k R I Z T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype Z] {q : R →+* qbar} {η : I → Option Z}
    (l : Receiver.Lift k q η) {entry : T → R}
    (D : Receiver.Control l.map entry) (τ : qbar →+* ℂ)

/-- Both the common and arc substitutions admit a path of ring maps.
The argument path can begin at an arbitrary point of the polydisc. -/
theorem receiver_series_curve {B : ℝ} (hB : D.slope (Emb.ofCompleted none τ) ≤ B)
    (z : unitInterval → Z → ℂ) (hz : Continuous z)
    (small : ∀ v j, ‖z v j‖ < exp (-(B + 1))) :
    ∃ χ : unitInterval → R →+* ℂ, (∀ a, Continuous fun v => χ v a) ∧
      ∀ v a, χ v a = eval τ (z v) (l.series a) := by
  have ha (v) := Control.series_absolute l D τ hB (z := z v) (fun j => (small v j).le)
  let b : Z → ℂ := fun _ => (exp (-(B + 1)) : ℂ)
  have hb (j) : ‖b j‖ = exp (-(B + 1)) := by
    unfold b
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have outer := Control.series_absolute l D τ hB (z := b) (fun j => (hb j).le)
  let χ (v : unitInterval) : R →+* ℂ :=
    (evalRingHom τ (z v)).comp (l.series.codRestrict (absoluteRing τ (z v)) (ha v))
  refine ⟨χ, ?_, fun _ _ => rfl⟩
  intro a
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have lt (j) : ‖z v j‖ < ‖b j‖ := (small v j).trans_eq (hb j).symm
  exact ((outer a).holomorphic lt (ha v a).regular).continuousAt.comp hz.continuousAt

def receiverHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

def receiverPolygon (x y : Z → ℂ) : Path (0 : Z → ℂ) y :=
  (Path.segment 0 x).trans (Path.segment x y)

private theorem polygon_last (x y : Z → ℂ) (v : unitInterval) (hv : 1 / 2 ≤ (v : ℝ)) :
    receiverPolygon x y v ∈ Set.range (Path.segment x y) := by
  have h : 2 * (v : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hv], by linarith only [v.property.2]⟩
  refine ⟨⟨_, h⟩, ?_⟩
  rw [← Path.extend_apply (Path.segment x y) h,
    ← Path.extend_apply (receiverPolygon x y) v.property]
  exact (Path.extend_trans_of_half_le (Path.segment 0 x) (Path.segment x y) hv).symm

theorem receiverPolygon_half (x y : Z → ℂ) : receiverPolygon x y receiverHalf = x := by
  rw [← Path.extend_apply (receiverPolygon x y) receiverHalf.property]
  change ((Path.segment 0 x).trans (Path.segment x y)).extend (1 / 2) = x
  rw [Path.extend_trans_of_half_le _ _ le_rfl, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
    Path.extend_zero]

private theorem polygon_bounds (x y : Z → ℂ) {ε δ : ℝ}
    (he : 0 ≤ ε) (hed : ε ≤ δ) (hx : ∀ j, ‖x j‖ ≤ δ) (hy : ∀ j, ‖x j - y j‖ ≤ ε) :
    (∀ v j, ‖x j - receiverPolygon x y v j‖ ≤ δ) ∧
    ∀ v : unitInterval, 1 / 2 ≤ (v : ℝ) → ∀ j, ‖x j - receiverPolygon x y v j‖ ≤ ε := by
  have z₀ : (0 : Z → ℂ) ∈ Metric.closedBall x δ := by
    rw [Metric.mem_closedBall, dist_comm, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (he.trans hed)).mpr hx
  have endpt : y ∈ Metric.closedBall x ε := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg he).mpr hy
  have first : Set.range (Path.segment 0 x) ⊆ Metric.closedBall x δ := by
    rw [Path.range_segment]
    exact (convex_closedBall _ _).segment_subset z₀ (Metric.mem_closedBall_self (he.trans hed))
  have second : Set.range (Path.segment x y) ⊆ Metric.closedBall x ε := by
    rw [Path.range_segment]
    exact (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self he) endpt
  have bound (v : unitInterval) {r : ℝ} (hr : receiverPolygon x y v ∈ Metric.closedBall x r)
      (j : Z) : ‖x j - receiverPolygon x y v j‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hr
    exact (norm_le_pi_norm (x - receiverPolygon x y v) j).trans hr
  refine ⟨fun v => bound v ?_, fun v hv => bound v (second (polygon_last x y v hv))⟩
  have h : receiverPolygon x y v ∈ Set.range (receiverPolygon x y) := Set.mem_range_self _
  rw [receiverPolygon, Path.trans_range] at h
  rcases h with h | h
  · exact first h
  · exact Metric.closedBall_subset_closedBall hed (second h)

variable {J : Type} [Fintype J] {d : Axes J} {E : IntermediateField ℚ qbar}
    (u : Axes.Inputs d E Z)

/-- At the physical vertex the whole chart ring specializes to the
substituted reading. Use absolute convergence at the real majorant,
so this identity also holds on functions outside the test set. -/
theorem receiver_series_read {B : ℝ} (hB : D.slope (Emb.ofCompleted none τ) ≤ B)
    {w : J → ℂ} (hw : Within (Emb.ofCompleted none τ) w u (chartDepth Z B 1)) (a : R) :
    eval τ (fun j => eval τ w (u.val j)) (l.series a) = eval τ w (l.read u a) := by
  unfold Within at hw
  rw [Emb.cHom_ofCompleted] at hw
  let p : Z → ℂ := fun j => (majPt u.subst τ w j : ℂ)
  have hp : (fun j => ‖p j‖) = majPt u.subst τ w := by
    funext j
    change ‖(majPt u.subst τ w j : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (maj_nonneg u.subst τ w j)]
  have small (j) : ‖p j‖ ≤ exp (-(B + 1)) := by
    rw [congrFun hp j, majPt, ite_eq_left (show j ∈ u.subst.moved from Finset.mem_univ j)]
    refine (hw j).2.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hg := geo_nonneg (fun _ : Z => 1) (h := fun _ => 1) (fun _ => one_pos)
    unfold chartDepth
    linarith only [hg]
  have ha := Control.series_absolute l D τ hB small a
  have hc : RunConv u.subst τ w (l.series a) := by
    refine ⟨fun j _ => (hw j).1, fun i hi j _ _ => l.nonneg a i hi j, ?_⟩
    refine ha.summable.congr fun i => ?_
    rw [term, norm_mul, norm_mon_eq_mon_norm, hp]
  have eq : subPt u.subst τ w = fun j => eval τ w (u.val j) := by
    funext j
    exact ite_eq_left (show j ∈ u.subst.moved from Finset.mem_univ j)
  rw [← eq]
  exact (hc.value (fun i hi j _ => l.nonneg a i hi j)).2.symm

set_option maxHeartbeats 400000 in
/-- One path reads the actual and ideal endpoints on the same sheet.
The larger radius controls every finite test throughout the path.
The smaller error measures only the second half from the held value. -/
theorem receiver_polygon {B : ℝ} (hB : D.slope (Emb.ofCompleted none τ) ≤ B)
    {w : J → ℂ} (hw : Within (Emb.ofCompleted none τ) w u (chartDepth Z B 1))
    {ε δ : ℝ} (he : 0 ≤ ε) (hed : ε ≤ δ) (hd : δ < exp (-chartDepth Z B 1))
    (hx : ∀ j, ‖eval τ w (u.val j)‖ ≤ δ) (y : Z → ℂ)
    (hy : ∀ j, ‖eval τ w (u.val j) - y j‖ ≤ ε) :
    ∃ χ : unitInterval → R →+* ℂ, (∀ a, Continuous fun v => χ v a) ∧
      χ 0 = τ.comp q ∧
      (∀ a, χ receiverHalf a = eval τ w (l.read u a)) ∧
      (∀ a, χ 1 a = eval τ y (l.series a)) ∧
      (∀ v j, ‖χ v (entry j) - τ (q (entry j))‖ ≤ 2 * inverseRate Z B * δ) ∧
      ∀ v : unitInterval, 1 / 2 ≤ (v : ℝ) → ∀ j,
        ‖χ receiverHalf (entry j) - χ v (entry j)‖ ≤ inverseRate Z B * ε := by
  let x := fun j => eval τ w (u.val j)
  let z := receiverPolygon x y
  obtain ⟨whole, latter⟩ := polygon_bounds x y he hed hx hy
  have room : 2 * exp (-chartDepth Z B 1) ≤ exp (-(B + 1)) := by
    have h : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
    have hg := geo_nonneg (fun _ : Z => 1) (h := fun _ => 1) (fun _ => one_pos)
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, chartDepth]
    linarith only [hg]
  have small (v j) : ‖z v j‖ < exp (-(B + 1)) := by
    have h : ‖z v j - x j‖ ≤ δ := (norm_sub_rev _ _).trans_le (whole v j)
    refine (norm_le_norm_sub_add (z v j) (x j)).trans_lt ?_
    exact (add_le_add h (hx j)).trans_lt ((by linarith only [hd] :
      δ + δ < 2 * exp (-chartDepth Z B 1)).trans_le room)
  obtain ⟨χ, cont, read⟩ := receiver_series_curve l D τ hB z z.continuous small
  have start : χ 0 = τ.comp q := by
    refine RingHom.ext fun a => ?_
    rw [read, z.source, TaylorPoint.eval_zero_point, l.constant, RingHom.comp_apply]
  have mid (a) : χ receiverHalf a = eval τ w (l.read u a) := by
    rw [read, show z receiverHalf = x from receiverPolygon_half x y]
    exact receiver_series_read l D τ u hB hw a
  refine ⟨χ, cont, start, mid, fun a => by rw [read, z.target], ?_, ?_⟩
  · have near (v j) : ‖χ receiverHalf (entry j) - χ v (entry j)‖ ≤ inverseRate Z B * δ := by
      rw [mid, read]
      exact Control.read_dist l D u τ hB hw (he.trans hed) hd (z v) (whole v) j
    intro v j
    have zero := near 0 j
    rw [start, RingHom.comp_apply] at zero
    refine (norm_sub_le_norm_sub_add_norm_sub _ (χ receiverHalf (entry j)) _).trans ?_
    rw [norm_sub_rev (χ v (entry j)), mul_assoc, two_mul]
    exact add_le_add (near v j) zero
  · intro v hv j
    rw [mid, read]
    exact Control.read_dist l D u τ hB hw he (hed.trans_lt hd) (z v) (latter v hv) j

end SectionConjecture.LogBound.TraceCharts
