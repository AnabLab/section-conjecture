import SectionConjecture.LogBound.SeedEstimates.StrictPoint
import SectionConjecture.LogBound.TraceCharts.TaylorPoint
import SectionConjecture.LogBound.TraceCharts.PathCoordinates

/-!
# The passive segment before choosing any cap or shift

Use the Taylor series read from vertex zero, at the price of the wire.
The resulting point at the end of the segment can be compared with any
lift of the same segment to the ordered chart by étale uniqueness.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport PeriodCalibration
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open FourierGates VolumeComparison Puiseux Arith MovingGates TraceCharts
open Specialize

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (w : Wire L ℓ σ)

/-- The mixed point with both moving axes set to zero. -/
def facePt (u : Spin) : w.U.Var → ℂ
  | none => 0
  | some i => if i = 0 then 0 else subPt w.s σ (w.palette u) (some i)

/-- Simultaneous convergence of the actual first marking at the
outer corner in the original variables, before substitution. -/
theorem first_corner :
    ∃ z : w.U.Var → ℂ, (∀ i, ‖z i‖ = rad (rootOrders w.M w.U)
      (w.w.h (Emb.ofCompleted none σ)) i) ∧
      ∀ y, Absolute σ z ((w.γ 0).1 y) := by
  let e := rootOrders w.M w.U
  let r := w.w.h (Emb.ofCompleted none σ)
  let z : w.U.Var → ℂ := fun i => rad e r i
  have hz (i) : ‖z i‖ = rad e r i := by simp [z, (rad_pos e r i).le]
  refine ⟨z, hz, fun y => ?_⟩
  obtain ⟨t, ht, hy⟩ := (w.lit 0).2
  obtain ⟨a, o, hp⟩ := hy y
  have H := (hp (Emb.ofCompleted none σ) 0).quote
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center, Emb.cHom_ofCompleted] at H
  exact H.bulk.absolute_arch rfl H.pole (z := z) (r := r)
    ⟨fun j => (hz j).le, fun j _ => hz j⟩ le_rfl () ()

/-- Every regular function of the chart is already priced by the
formal marking at vertex zero. -/
theorem face_corner (room : w.Room) (u : Spin) :
    ∃ z : w.U.Var → ℂ, (∀ f, Absolute σ z (TaylorPoint.chartSeries w.U w.M.q f)) ∧
      ∀ i, ‖w.facePt u i‖ < ‖z i‖ := by
  obtain ⟨z, hz, h⟩ := w.first_corner
  refine ⟨z, fun f => ?_, fun i => ?_⟩
  · have H := h (algebraMap w.S.C.B w.M.F.A (algebraMap w.S.A w.S.C.B f))
    rw [(w.γ 0).2.base] at H
    exact H
  · rw [hz]
    apply lt_of_le_of_lt _ ((w.strict_point room u).1 i)
    cases i with
    | none => simp [facePt]
    | some i => by_cases h : i = 0 <;> simp [facePt, h]

/-- This path starts on the original chart with the given embedding.
Its final evaluation uses only the passive coordinates. -/
theorem passive_path (room : w.Room) (u : Spin) :
    ∃ π : unitInterval → w.S.A →+* ℂ, Continuous π ∧ π 0 = σ.comp w.M.q ∧
      (∀ t, π t (w.U.u 0) = σ (w.M.q (w.U.u 0))) ∧
      (∀ t (i : Fin w.U.g), π t (w.U.u i.succ) = σ (w.M.q (w.U.u i.succ)) +
        (t : ℝ) * subPt w.s σ (w.palette u) (some i.succ)) ∧
      ∀ f, π 1 f = eval σ (w.facePt u) (TaylorPoint.chartSeries w.U w.M.q f) := by
  obtain ⟨z, hz, h⟩ := w.face_corner room u
  let d (t : unitInterval) : w.U.Var → ℂ := fun i => (t : ℝ) * w.facePt u i
  have hd : Continuous d := continuous_pi fun i => by
    unfold d
    fun_prop
  have small (t : unitInterval) (i) : ‖d t i‖ < ‖z i‖ := by
    simp only [d, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (h i)
  have abs (t) (f) : Absolute σ (d t) (TaylorPoint.chartSeries w.U w.M.q f) := by
    have reg := TaylorPoint.support_chartSeries w.U w.M.q f
    have hr : ∀ i ∈ (TaylorPoint.chartSeries w.U w.M.q f).support,
        ∀ j, d t j = 0 → 0 ≤ i j := fun i hi j _ => reg i hi j
    obtain ⟨m, hm, hb⟩ := (hz f).normalSeriesAt (small t) hr
    exact ⟨hr, hm.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => (hb.self_of_nhds i).2⟩
  let π t := TaylorPoint.point w.U w.M.q σ (d t) (abs t)
  refine ⟨π, continuous_points.mpr (fun f => ?_), RingHom.ext (fun f => ?_),
    fun t => ?_, fun t i => ?_, fun f => ?_⟩
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    have he : ContinuousAt (fun v => eval σ v (TaylorPoint.chartSeries w.U w.M.q f)) (d t) :=
      ((hz f).holomorphic (small t) (abs t f).regular).continuousAt
    exact he.comp (f := d) (x := t) hd.continuousAt
  · have h0 : d 0 = 0 := by ext; simp [d]
    simp only [π, TaylorPoint.point_apply, h0, TaylorPoint.eval_chartSeries_zero,
      RingHom.comp_apply]
  · simp [π, TaylorPoint.point_apply, TaylorPoint.eval_chartSeries_u, d, facePt]
  · simp [π, TaylorPoint.point_apply, TaylorPoint.eval_chartSeries_u, d, facePt]
  · have h1 : d 1 = w.facePt u := by ext; simp [d]
    simp only [π, TaylorPoint.point_apply, h1]

/-- Compare the chosen path with another presentation of the same
segment, for instance after restricting from a larger chart. -/
theorem passive_unique {π π' : unitInterval → w.S.A →+* ℂ}
    (cont : Continuous π) (cont' : Continuous π') (start : π 0 = π' 0)
    (axis : ∀ t, π t (w.U.u 0) = π' t (w.U.u 0))
    (pass : ∀ t (i : Fin w.U.g), π t (w.U.u i.succ) = π' t (w.U.u i.succ)) :
    π = π' := by
  have h : Set.EqOn π π' Set.univ := by
    refine EtaleLift.eqOn_of_coords w.U isPreconnected_univ
      (fun f => (continuous_points.mp cont f).continuousOn)
      (fun f => (continuous_points.mp cont' f).continuousOn) ?_ (Set.mem_univ 0) start
    intro t _ i
    cases i using Fin.cases with
    | zero => exact axis t
    | succ j => exact pass t j
  exact funext fun t => h (Set.mem_univ t)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
