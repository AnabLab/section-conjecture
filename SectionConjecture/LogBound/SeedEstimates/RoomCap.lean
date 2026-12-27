import SectionConjecture.LogBound.SeedEstimates.ArchSlice
import SectionConjecture.LogBound.TraceCharts.EndpointBase
import SectionConjecture.LogBound.TraceCharts.PathCoordinates

/-!
# A single analytic sheet on a rooted path

Trmark 155–174, 187–220. Express the actual motion in the mixed coordinates,
including passive displacements. Compare the two lifts first on the base
chart and then on the finite level, allowing a nonzero starting displacement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds FourierGates Transport PeriodCalibration
open VolumeComparison Puiseux TraceCharts MarkedCharts

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ}

def displacement (w : ArchSlice.Wire L ℓ σ) (η : Polynomial w.S.A →+* ℂ) :
    w.U.Var → ℂ
  | none => η Polynomial.X
  | some i => η (Polynomial.C (w.U.u i)) - σ (w.M.q (w.U.u i))

def Inside (M : w.M.RoomLift w.U) (v : w.U.Var → ℂ) : Prop :=
  ∀ f, ∃ z : w.U.Var → ℂ, Absolute σ z (RoomEndpoint.series M f) ∧
    ∀ i, ‖v i‖ < ‖z i‖

variable {M : w.M.RoomLift w.U} {v : w.U.Var → ℂ}

/-- The series of a capped element has no polar exponents. -/
theorem Inside.absolute (h : Inside (w := w) M v) (f : M.r.E) :
    Absolute σ v (RoomEndpoint.series M f) := by
  have reg : ∀ i ∈ (RoomEndpoint.series M f).support, ∀ j, v j = 0 → 0 ≤ i j := by
    intro i hi
    have hi' : 0 ≤ i := by_contra fun hn => hi (coeff_sew_of_not_nonneg _ hn)
    exact fun j _ => hi' j
  obtain ⟨z, hz, hlt⟩ := h f
  obtain ⟨m, hm, hb⟩ := hz.normalSeriesAt hlt reg
  exact ⟨reg, hm.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => (hb.self_of_nhds i).2⟩

/-- The comparison can start on the displaced face. Only the starting
value and absolute convergence in the interior are used. -/
theorem continue_eval (M : w.M.RoomLift w.U) (q : unitInterval → M.r.E →+* ℂ)
    (hc : ∀ f, Continuous (fun t => q t f))
    (hi : ∀ t, Inside (w := w) M (displacement w ((q t).comp M.r.rail)))
    (hs : ∀ f, eval σ (displacement w ((q 0).comp M.r.rail)) (RoomEndpoint.series M f) =
      q 0 f) :
    ∀ f, eval σ (displacement w ((q 1).comp M.r.rail)) (RoomEndpoint.series M f) = q 1 f := by
  let d (t) := displacement w ((q t).comp M.r.rail)
  have hd : Continuous d := by
    apply continuous_pi
    rintro (_ | j)
    · exact hc _
    · exact (hc _).sub continuous_const
  let p (t) := RoomEndpoint.evalPoint M σ (d t) (hi t).absolute
  have hp (f) : Continuous (fun t => p t f) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨z, hz, hlt⟩ := hi t f
    have he : ContinuousAt (fun v => eval σ v (RoomEndpoint.series M f)) (d t) :=
      (hz.holomorphic hlt ((hi t).absolute f).regular).continuousAt
    exact he.comp (f := d) (x := t) hd.continuousAt
  have start : p 0 = q 0 := RingHom.ext hs
  let ι := M.r.rail.comp Polynomial.C
  have same : Set.EqOn (fun t => (p t).comp ι) (fun t => (q t).comp ι) Set.univ := by
    refine EtaleLift.eqOn_of_coords w.U isPreconnected_univ
      (fun f => (hp (ι f)).continuousOn) (fun f => (hc (ι f)).continuousOn) ?_
      (Set.mem_univ 0) (congrArg (fun v : M.r.E →+* ℂ => v.comp ι) start)
    intro t _ i
    change eval σ (d t) (RoomEndpoint.series M (M.r.rail (Polynomial.C (w.U.u i)))) =
      q t (M.r.rail (Polynomial.C (w.U.u i)))
    rw [EndpointBase.series_rail_C,
      TaylorPoint.eval_chartSeries_u]
    simp [d, displacement]
  let _ := M.r.rail.toAlgebra
  have : Algebra.Etale (Polynomial w.S.A) M.r.E := M.r.rail_etale
  have agree : Set.EqOn p q Set.univ := by
    refine EtaleLift.eqOn_of_isPreconnected (P := Polynomial w.S.A) isPreconnected_univ
      (fun f => (hp f).continuousOn) (fun f => (hc f).continuousOn)
      ?_ (Set.mem_univ 0) start
    intro t ht
    have h : (p t).comp M.r.rail = (q t).comp M.r.rail := by
      refine Polynomial.ringHom_ext (RingHom.congr_fun (same ht)) ?_
      change eval σ (d t) (RoomEndpoint.series M (M.r.rail Polynomial.X)) =
        q t (M.r.rail Polynomial.X)
      rw [EndpointBase.series_rail_X,
        EndpointBase.eval_sew_X_none]
      rfl
    exact RingHom.congr_fun h
  exact RingHom.congr_fun (agree (Set.mem_univ 1))

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
