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
* `evalPoint_eq_of_ray`, `eval_marking_eq_mark_of_ray`: **the endpoint comparison along the
  ray** `τ • w`. A continuous family of points of the chart (the moving chart) and of the room
  (a continued sheet) along the ray, through the constant terms of the lift, gives the evaluated
  lift and the evaluated mixed marking at the endpoint. This uses only absolute convergence at
  the endpoint (`TaylorPoint.eval_eq_of_ray`), not the corners of
  `RoomEndpoint.eval_marking_eq_sheetMarks`.
* `eval_marking_eq_markFamily_of_ray`: the same on a polydisk of sheets of the room, along a
  ray slice: the evaluated mixed marking is the continued marking of the sheet through the
  constant terms of the lift.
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

/-! ### The endpoint comparison along the ray -/

/-- **Along the ray to the endpoint, the evaluated lift is the continued point of the room.**
Let the lift converge absolutely at `w`. Let `b τ` (`‖τ‖ ≤ 1`) be a continuous family of points
of the chart over the coordinates `q (u i) + τ w (some i)` with `b 0 = q` (the moving chart), and
`v τ` a continuous family of points of the room over `(b τ, τ w none)` (a continued sheet), with
the constant terms of the lift at `τ = 0`. Then the evaluated lift at `w` is `v 1`. -/
theorem evalPoint_eq_of_ray (b : ℂ → S.A →+* ℂ)
    (hb : ∀ f, ContinuousOn (fun τ => b τ f) (Metric.closedBall 0 1)) (hb0 : b 0 = σ₀.comp M.q)
    (hbu : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ i,
      b τ (U.u i) = σ₀ (M.q (U.u i)) + τ * w (some i))
    (v : ℂ → L.r.E →+* ℂ) (hv : ∀ x, ContinuousOn (fun τ => v τ x) (Metric.closedBall 0 1))
    (hvb : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ P : S.A[X],
      v τ (L.r.rail P) = P.eval₂ (b τ) (τ * w none))
    (hv0 : ∀ x, v 0 x = σ₀ (MvPowerSeries.constantCoeff (L.δ x))) :
    RoomEndpoint.evalPoint L σ₀ w habs = v 1 := by
  have hsupp : ∀ x, ∀ i ∈ (RoomEndpoint.series L x).support, 0 ≤ i :=
    fun _ _ hi => by_contra fun h => hi (coeff_sew_of_not_nonneg _ h)
  have hτ : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ x,
      Absolute σ₀ (τ • w) (RoomEndpoint.series L x) :=
    fun τ h x => TaylorPoint.absolute_smul σ₀ (hsupp x) (habs x) (by simpa using h)
  have hmul : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ τ' ∈ Metric.closedBall (0 : ℂ) 1,
      τ' * τ ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro τ h τ' h'
    simp only [Metric.mem_closedBall, dist_zero_right, norm_mul] at h h' ⊢
    nlinarith [norm_nonneg τ, norm_nonneg τ']
  have hchart : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ f,
      eval σ₀ (τ • w) (TaylorPoint.chartSeries U M.q f) = b τ f := by
    intro τ h f
    have := TaylorPoint.eval_chartSeries_eq U M.q σ₀ (τ • w)
      (fun f => series_rail_C L f ▸ hτ τ h _) (fun τ' => b (τ' * τ))
      (fun f => (hb f).comp (continuous_id.mul continuous_const).continuousOn
        fun τ' h' => hmul τ h τ' h')
      (by simp [hb0]) (fun τ' h' i => by
        rw [hbu _ (hmul τ h τ' h') i, Pi.smul_apply, smul_eq_mul, mul_assoc]) f
    simpa using this
  ext x
  rw [RoomEndpoint.evalPoint_apply]
  refine TaylorPoint.eval_eq_of_ray σ₀ (P := L.r.D) (RoomEndpoint.series L) hsupp habs v hv
    (fun τ h d => ?_) (fun x => ?_) x
  · have e : (v τ).comp (algebraMap L.r.D L.r.E) =
        (RoomEndpoint.evalPoint L σ₀ (τ • w) (hτ τ h)).comp (algebraMap L.r.D L.r.E) := by
      have := L.r.ld
      refine IsLocalization.ringHom_ext (Submonoid.powers (shade S.C S.c M.e))
        (Polynomial.ringHom_ext (fun f => ?_) ?_)
      · change v τ (L.r.rail (C f)) = RoomEndpoint.evalPoint L σ₀ (τ • w) _ (L.r.rail (C f))
        rw [hvb τ h, eval₂_C, RoomEndpoint.evalPoint_apply, series_rail_C, hchart τ h f]
      · change v τ (L.r.rail X) = RoomEndpoint.evalPoint L σ₀ (τ • w) _ (L.r.rail X)
        rw [hvb τ h, eval₂_X, RoomEndpoint.evalPoint_apply, series_rail_X, eval_sew_X_none,
          Pi.smul_apply, smul_eq_mul]
    exact DFunLike.congr_fun e d
  · rw [hv0, RoomEndpoint.series, RingHom.comp_apply,
      show (0 : U.Var → ℤ) = Sew.extend U.Var 0 from (map_zero _).symm, coeff_sew,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

include habs in
/-- **The endpoint comparison along the ray.** Under the hypotheses of `evalPoint_eq_of_ray`,
where the mixed marking converges and the peg does not vanish at the endpoint, the evaluated
mixed marking is the marking of the continued point `v 1` of the room. Only the absolute
convergence at the endpoint is used. -/
theorem eval_marking_eq_mark_of_ray (b : ℂ → S.A →+* ℂ)
    (hb : ∀ f, ContinuousOn (fun τ => b τ f) (Metric.closedBall 0 1)) (hb0 : b 0 = σ₀.comp M.q)
    (hbu : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ i,
      b τ (U.u i) = σ₀ (M.q (U.u i)) + τ * w (some i))
    (v : ℂ → L.r.E →+* ℂ) (hv : ∀ x, ContinuousOn (fun τ => v τ x) (Metric.closedBall 0 1))
    (hvb : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ P : S.A[X],
      v τ (L.r.rail P) = P.eval₂ (b τ) (τ * w none))
    (hv0 : ∀ x, v 0 x = σ₀ (MvPowerSeries.constantCoeff (L.δ x))) (f : M.F.A)
    (hm : Absolute σ₀ w (L.marking f)) (hpeg : v 1 L.r.peg ≠ 0) :
    eval σ₀ w (L.marking f) = RoomMarks.mark L.r (v 1) hpeg f := by
  have he := evalPoint_eq_of_ray L σ₀ habs b hb hb0 hbu v hv hvb hv0
  have hpeg' : RoomEndpoint.evalPoint L σ₀ w habs L.r.peg ≠ 0 := by
    rw [he]
    exact hpeg
  rw [RoomEndpoint.eval_marking_eq_mark L σ₀ w habs f hm hpeg',
    RoomEndpoint.mark_congr L.r he hpeg' hpeg]

/-! ### Along a ray slice of a polydisk of sheets -/

variable {ι : Type} [Fintype ι] {c₀ : ι → ℂ} {ρ : ℝ} {a : (ι → ℂ) → S.A →+* ℂ}
  {t : (ι → ℂ) → ℂ} {p₀ : L.r.D →+* ℂ}

include habs in
/-- **The endpoint comparison on a polydisk of sheets, along a ray slice.** Let the room have
its sheets `Sh` over a polydisk, above the base family of points `a` of the chart and values `t`
of the root variable, where `shade` does not vanish. Let a slice `emb` of the closed unit disc
into the polydisk run along the ray: the chart coordinates at `emb τ` are `q (u i) + τ w (some
i)` and the root variable is `τ w none`. If the sheet `i` passes through the constant terms of
the lift at `emb 0`, the evaluated mixed marking at `w` is the continued marking of that sheet
at `emb 1`. Only the absolute convergence of the lift at the endpoint is used. -/
theorem eval_marking_eq_markFamily_of_ray
    (Sh : DiskSheets L.r.E c₀ ρ (RoomMarks.baseFamily L.r a t p₀))
    (ha : ∀ f, ContinuousOn (fun y => a y f) (Metric.ball c₀ ρ))
    (hshade : ∀ y ∈ Metric.ball c₀ ρ, (shade S.C S.c M.e).eval₂ (a y) (t y) ≠ 0)
    {emb : ℂ → ι → ℂ} (hemb : ContinuousOn emb (Metric.closedBall 0 1))
    (hmaps : Set.MapsTo emb (Metric.closedBall 0 1) (Metric.ball c₀ ρ))
    (hau : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ i,
      a (emb τ) (U.u i) = σ₀ (M.q (U.u i)) + τ * w (some i))
    (ht : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, t (emb τ) = τ * w none)
    (i : Fin (Module.finrank L.r.D L.r.E))
    (hi : ∀ x, Sh.b i (emb 0) x = σ₀ (MvPowerSeries.constantCoeff (L.δ x)))
    (q₀ : M.F.A →+* ℂ) (f : M.F.A) (hm : Absolute σ₀ w (L.marking f))
    (hpeg : Sh.b i (emb 1) L.r.peg ≠ 0) :
    eval σ₀ w (L.marking f) = RoomMarks.markFamily L.r (Sh.b i) q₀ (emb 1) f := by
  have habove : ∀ τ (h : τ ∈ Metric.closedBall (0 : ℂ) 1), ∀ x,
      Sh.b i (emb τ) (algebraMap L.r.D L.r.E x) =
        RoomMarks.basePoint L.r (a (emb τ)) (t (emb τ)) (hshade _ (hmaps h)) x := by
    intro τ h x
    rw [Sh.above i (hmaps h) x, RoomMarks.baseFamily_of_ne L.r a t p₀ (hshade _ (hmaps h))]
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  -- at the start of the ray, the chart point is the centre of the chart
  have ha0 : a (emb 0) = σ₀.comp M.q := by
    ext g
    have e := RoomMarks.rail_of_above L.r (habove 0 h0) (C g)
    rw [eval₂_C, hi] at e
    have e' := TaylorPoint.eval_chartSeries_zero U M.q σ₀ g
    rw [TaylorPoint.eval_zero_point, ← series_rail_C L g, RoomEndpoint.series,
      RingHom.comp_apply, show (0 : U.Var → ℤ) = Sew.extend U.Var 0 from (map_zero _).symm,
      coeff_sew, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at e'
    rw [← e, e', RingHom.comp_apply]
  rw [eval_marking_eq_mark_of_ray L σ₀ habs (fun τ => a (emb τ))
      (fun g => (ha g).comp hemb hmaps) ha0 hau (fun τ => Sh.b i (emb τ))
      (fun x τ h => (Sh.holo i x _ (hmaps h)).continuousAt.comp_continuousWithinAt (hemb τ h))
      (fun τ h P => by rw [RoomMarks.rail_of_above L.r (habove τ h), ht τ h]) hi f hm hpeg,
    RoomMarks.markFamily_of_ne L.r _ q₀ hpeg]

end EndpointBase

end

end SectionConjecture.LogBound.TraceCharts
