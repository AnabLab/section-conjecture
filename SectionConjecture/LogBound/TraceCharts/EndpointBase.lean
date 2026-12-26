import SectionConjecture.LogBound.TraceCharts.RoomEndpoint
import SectionConjecture.LogBound.TraceCharts.TaylorPoint

/-!
# The base condition at an endpoint

Part (I4d) of #2120 (plan in comment 8094345431, step 4). The endpoint comparison
`RoomEndpoint.eval_marking_eq_sheetMarks` asks that the evaluated room lift lie over the base
family of the room (`hbase`). A room lift `L` sits over the Taylor expansion of the chart:
`L.δ.comp L.r.rail = eval₂ (rename some ∘ U.taylor M.q) (X none)`. So where `L` converges
absolutely at `w`:
* `series_rail`, `series_rail_C`: on the rail the lift is the Taylor series of the chart
  (`TaylorPoint.chartSeries`) with the root variable `X none` for `X`;
* `evalPoint_rail`, `evalPoint_algebraMap`: the evaluated lift on the base `r.D` of the room is
  `RoomMarks.basePoint` over the evaluated Taylor series `TaylorPoint.point` and the value
  `w none` of the root variable;
* `eval_series_eq_baseFamily`: hence `hbase` for any base family `RoomMarks.baseFamily` that is
  at that point (by `TaylorPoint.eval_chartSeries_eq`, the lifted point of the moving chart).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux MarkedCharts Polynomial

namespace EndpointBase

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U)
  (σ₀ : qbar →+* ℂ)

/-- On the rail, the lift is the Taylor series of the chart with the root variable for `X`. -/
theorem series_rail (P : S.A[X]) :
    RoomEndpoint.series L (L.r.rail P) =
      P.eval₂ (TaylorPoint.chartSeries U M.q) (sew U.Var qbar (MvPowerSeries.X none)) := by
  have h := RingHom.congr_fun L.lift P
  simp only [RingHom.comp_apply, coe_eval₂RingHom] at h
  rw [RoomEndpoint.series, RingHom.comp_apply, h, hom_eval₂]
  rfl

theorem series_rail_C (f : S.A) :
    RoomEndpoint.series L (L.r.rail (C f)) = TaylorPoint.chartSeries U M.q f := by
  rw [series_rail, eval₂_C]

theorem series_rail_X :
    RoomEndpoint.series L (L.r.rail X) = sew U.Var qbar (MvPowerSeries.X none) := by
  rw [series_rail, eval₂_X]

theorem eval_sew_X_none (w : U.Var → ℂ) :
    eval σ₀ w (sew U.Var qbar (MvPowerSeries.X none)) = w none := by
  rw [MvPowerSeries.X_def, sew_monomial, eval_single, Sew.mon_extend_single, map_one, one_mul,
    pow_one]

variable {w : U.Var → ℂ} (habs : ∀ x, Absolute σ₀ w (RoomEndpoint.series L x))

include habs in
theorem absolute_chartSeries (f : S.A) : Absolute σ₀ w (TaylorPoint.chartSeries U M.q f) :=
  series_rail_C L f ▸ habs _

/-- The evaluated Taylor series of the chart at `w`. -/
abbrev basePt : S.A →+* ℂ := TaylorPoint.point U M.q σ₀ w (absolute_chartSeries L σ₀ habs)

/-- **On the rail, the evaluated lift is polynomial evaluation** at the evaluated Taylor series
and the value of the root variable. -/
theorem evalPoint_rail :
    (RoomEndpoint.evalPoint L σ₀ w habs).comp L.r.rail =
      eval₂RingHom (basePt L σ₀ habs) (w none) := by
  refine Polynomial.ringHom_ext (fun f => ?_) ?_
  · rw [RingHom.comp_apply, RoomEndpoint.evalPoint_apply, series_rail_C, coe_eval₂RingHom,
      eval₂_C, TaylorPoint.point_apply]
  · rw [RingHom.comp_apply, RoomEndpoint.evalPoint_apply, series_rail_X, eval_sew_X_none,
      coe_eval₂RingHom, eval₂_X]

/-- `shade` does not vanish at the evaluated point: it is a unit on the base of the room. -/
theorem shade_ne_zero : (shade S.C S.c M.e).eval₂ (basePt L σ₀ habs) (w none) ≠ 0 := by
  have h := RingHom.congr_fun (evalPoint_rail L σ₀ habs) (shade S.C S.c M.e)
  rw [coe_eval₂RingHom] at h
  rw [← h, RingHom.comp_apply, Room.rail, RingHom.comp_apply]
  have := L.r.ld
  exact ((IsLocalization.Away.algebraMap_isUnit (shade S.C S.c M.e)).map
    ((RoomEndpoint.evalPoint L σ₀ w habs).comp (algebraMap L.r.D L.r.E))).ne_zero

/-- **The evaluated lift lies over the base point of the room** at the evaluated Taylor series
and the value of the root variable. -/
theorem evalPoint_algebraMap :
    (RoomEndpoint.evalPoint L σ₀ w habs).comp (algebraMap L.r.D L.r.E) =
      RoomMarks.basePoint L.r (basePt L σ₀ habs) (w none) (shade_ne_zero L σ₀ habs) := by
  have := L.r.ld
  refine IsLocalization.ringHom_ext (Submonoid.powers (shade S.C S.c M.e))
    (RingHom.ext fun P => ?_)
  have h := RingHom.congr_fun (evalPoint_rail L σ₀ habs) P
  rw [Room.rail] at h
  simp only [RingHom.comp_apply, coe_eval₂RingHom] at h ⊢
  rw [RoomMarks.basePoint_algebraMap, h]

/-- **The base condition of the endpoint comparison.** Along a base family of the room which
is at the evaluated Taylor series `a` and at the value `w none` of the root variable, the
evaluated lift lies over the base family. -/
theorem eval_series_eq_baseFamily {T : Type} (a : T → S.A →+* ℂ) (t : T → ℂ)
    (p₀ : L.r.D →+* ℂ) {z : T} (ha : a z = basePt L σ₀ habs) (ht : t z = w none)
    (d : L.r.D) :
    eval σ₀ w (RoomEndpoint.series L (algebraMap L.r.D L.r.E d)) =
      RoomMarks.baseFamily L.r a t p₀ z d := by
  have hne : (shade S.C S.c M.e).eval₂ (a z) (t z) ≠ 0 := by
    rw [ha, ht]
    exact shade_ne_zero L σ₀ habs
  have key : ∀ (a' : S.A →+* ℂ) (t' : ℂ) (h' : (shade S.C S.c M.e).eval₂ a' t' ≠ 0),
      a' = basePt L σ₀ habs → t' = w none →
        RoomMarks.basePoint L.r a' t' h' =
          RoomMarks.basePoint L.r (basePt L σ₀ habs) (w none) (shade_ne_zero L σ₀ habs) := by
    rintro a' t' h' rfl rfl
    rfl
  rw [RoomMarks.baseFamily_of_ne L.r a t p₀ hne, key _ _ hne ha ht,
    ← evalPoint_algebraMap L σ₀ habs, RingHom.comp_apply, RoomEndpoint.evalPoint_apply]

end EndpointBase

end

end SectionConjecture.LogBound.TraceCharts
