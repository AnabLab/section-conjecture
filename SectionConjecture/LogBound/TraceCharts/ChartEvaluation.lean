import SectionConjecture.AbelianVarieties.AtlasLine
import SectionConjecture.LogBound.PeriodBoxes.Perturbation
import SectionConjecture.LogBound.TraceCharts.MarkingCover

/-!
# The evaluation of an origin chart at the absolute point

The input (I2) of #2120 for the étale cover of the window index. The
translated open of the marking cover lives on an origin chart `O` of
an abelian variety `G` over `k`, the base change of `A` over `F` along
`incl : F →+* k`. The point at `z : Space g` is the absolute point
`(model A).exp (Vertical.base F ℂ) (ℓ z)` (with `ℓ = q.lie` in the H setup),
transported to `G` along the cartesian square `a` of the base change.
Here `ℂ` is a `k`-algebra extending the ground embedding of `F`.

* `chartValue`: the evaluation of `O.R` at a complex point of `G`, by
  `Chart.exists_point_iff` (at the origin off the chart).
* `pointAt`: the transported absolute point. It is
  `exp` of `(model G)` along `pullAlong (model A) a` at a complex
  linear function of `z` (`Cart.symm_pt_exp`), so every element of
  `O.R` evaluates holomorphically where the point stays on the chart
  (`analyticAt_chartValue`, via `Chart.eval_point` and
  `AGp.analyticAt_exp`).
* `evaluation`: the `Evaluation` of #2853 from the two remaining
  inputs on the open `S`: the point stays on the chart and `C.P.d`
  does not vanish there. Periodicity comes from that of the absolute
  point. The cover `C` may be translated along any embedding `σ`;
  the evaluation is over `algebraMap k ℂ` (`evaluation_emb`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section
open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence Topology Filter
open Trace TraceRows AV Vertical

section ChartValue

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k} (O : OriginChart G)

open Classical in
/-- The evaluation of the chart ring at a complex point of the
abelian variety; at the origin if the point is off the chart. -/
def chartValue (x : G.Point ℂ) : O.R →+* ℂ :=
  if h : ∃ f : O.R →ₐ[k] ℂ, O.point f = x then h.choose.toRingHom
  else (Algebra.ofId k ℂ).toRingHom.comp O.origin.toRingHom

theorem chartValue_point (f : O.R →ₐ[k] ℂ) : chartValue O (O.point f) = f.toRingHom := by
  unfold chartValue
  split_ifs with h
  · rw [O.point_injective h.choose_spec]
  · exact absurd ⟨f, rfl⟩ h

theorem chartValue_comp (x : G.Point ℂ) :
    (chartValue O x).comp (algebraMap k O.R) = algebraMap k ℂ := by
  unfold chartValue
  split_ifs with h
  · exact RingHom.ext fun c => h.choose.commutes c
  · exact RingHom.ext fun c => by simp

/-- On the chart, the value of an element of the chart ring is the
value of any raw function restricting to it. -/
theorem chartValue_eval {x : G.Point ℂ} (hx : (schemePt x).support ∈ O.emb.opensRange)
    (r : O.R) {t : G.sch.left.Raw} (ht : O.emb.rawMap t = Sp.raw r) :
    chartValue O x r = (schemePt x).eval t := by
  obtain ⟨f, rfl⟩ := (O.exists_point_iff x).mpr hx
  rw [chartValue_point, Chart.eval_point, ht, Sp.eval_raw, Sp.toRingHom_pt]

omit [Algebra k ℂ] in
/-- A raw function restricting to an element of the chart ring is
regular on the chart. -/
theorem regAt_of_rawMap {p : G.sch.left} (hp : p ∈ O.emb.opensRange) (r : O.R)
    {t : G.sch.left.Raw} (ht : O.emb.rawMap t = Sp.raw r) : G.sch.left.RegAt p t := by
  obtain ⟨p, rfl⟩ := hp
  exact (O.emb.regAt_rawMap_iff p t).mp (ht ▸ Sp.regAt_raw r p)

end ChartValue

section Point

variable {F k : Type} [Field F] [Field k] [Algebra F ℂ] [Algebra k ℂ]
  {A : AbVar F} {G : AbVar k} {incl : F →+* k}
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)

include hincl in
theorem base_over : (Sp.map incl).pt (Vertical.base k ℂ) = Vertical.base F ℂ := by
  rw [Sp.map_pt, Sp.toRingHom_pt, hincl]

/-- The complex point of `G` above a complex point of `A`. -/
def pointOver (P : (model A).pt (Vertical.base F ℂ)) : G.Point ℂ :=
  (points G ℂ).symm ((AGp.cartAlong (model A) a).pt (base_over hincl) |>.symm P)

theorem schemePt_pointOver (P : (model A).pt (Vertical.base F ℂ)) :
    schemePt (pointOver hincl a P) =
      ((AGp.cartAlong (model A) a).pt (base_over hincl) |>.symm P).val :=
  rfl

variable {g : ℕ} (ℓ : Space g ≃ₗ[ℂ] (model A).Lie (Vertical.base F ℂ))

/-- The transported absolute point at `z`. -/
def pointAt (z : Space g) : G.Point ℂ :=
  pointOver hincl a ((model A).exp (Vertical.base F ℂ) (ℓ z))

/-- The same point as an exponential on `G`, at a linear function. -/
theorem schemePt_pointAt (z : Space g) :
    schemePt (pointAt hincl a ℓ z) =
      ((AGp.pullAlong (model A) a).exp (Vertical.base k ℂ)
        (((AGp.cartAlong (model A) a).d (base_over hincl)).symm (ℓ z))).val := by
  have := AGp.ExpTheory.assembled
  rw [pointAt, schemePt_pointOver, AGp.Cart.symm_pt_exp]

/-- The absolute point is periodic for the period basis of a box. -/
theorem exp_periodic {c : PeriodBoxes.Coordinates A (2 * g)} {Λ : Trace.Basis g}
    (hΛ : ∀ x, c.point (project Λ x) = (model A).exp (Vertical.base F ℂ) (ℓ x))
    (m : Fin (2 * g) → ℤ) (x : Space g) :
    (model A).exp (Vertical.base F ℂ) (ℓ (x + period Λ m)) =
      (model A).exp (Vertical.base F ℂ) (ℓ x) := by
  rw [← hΛ, ← hΛ, InternalSheets.Cover.project_period]

variable (O : OriginChart G)

/-- Every element of the chart ring evaluates holomorphically at the
transported absolute point, on an open where the point stays on the
chart. -/
theorem analyticAt_chartValue {S : Set (Space g)} (hS : IsOpen S)
    (hin : ∀ z ∈ S, (schemePt (pointAt hincl a ℓ z)).support ∈ O.emb.opensRange)
    (r : O.R) {z : Space g} (hz : z ∈ S) :
    AnalyticAt ℂ (fun y => chartValue O (pointAt hincl a ℓ y) r) z := by
  let := AGp.ExpTheory.assembled
  obtain ⟨t, ht⟩ := O.emb.rawMap_surjective (Sp.raw r)
  let L := ℓ.trans ((AGp.cartAlong (model A) a).d (base_over hincl)).symm
  have hreg : (AGp.pullAlong (model A) a).alg.X.RegAt
      ((AGp.pullAlong (model A) a).exp (Vertical.base k ℂ) (L z)).val.support t := by
    have h := hin z hz
    rw [schemePt_pointAt] at h
    exact regAt_of_rawMap O h r ht
  have han : AnalyticAt ℂ
      (fun y => ((AGp.pullAlong (model A) a).exp (Vertical.base k ℂ) (L y)).val.eval t) z :=
    (AGp.analyticAt_exp (L z) t hreg).comp (L.toContinuousLinearEquiv.analyticAt z)
  refine han.congr ?_
  filter_upwards [hS.mem_nhds hz] with y hy
  rw [chartValue_eval O (hin y hy) r ht, schemePt_pointAt]
  rfl

end Point

section Evaluation

variable {F k : Type} [Field F] [Field k] [Algebra F ℂ] [Algebra k ℂ]
  {A : AbVar F} {G : AbVar k} {incl : F →+* k}
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {g : ℕ} (ℓ : Space g ≃ₗ[ℂ] (model A).Lie (Vertical.base F ℂ))
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : TorusCharts.Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {O : OriginChart G} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
  {σ : k →+* ℂ} (C : D.OnCover s z σ) {Λ : Trace.Basis g} {S : Set (Space g)}

/-- **The evaluation (I2)** of the translated open at the transported
absolute point. Inputs: the absolute point is periodic, `S` is open,
the point stays on the chart over `S`, and `C.P.d` does not vanish at
it there. Its embedding is `algebraMap k ℂ`, any extension of the
ground embedding; the cover `C` may have been translated along
another embedding `σ`. -/
def evaluation
    (hper : ∀ m x, (model A).exp (Vertical.base F ℂ) (ℓ (x + period Λ m)) =
      (model A).exp (Vertical.base F ℂ) (ℓ x))
    (hS : IsOpen S)
    (hin : ∀ x ∈ S, (schemePt (pointAt hincl a ℓ x)).support ∈ O.emb.opensRange)
    (hd : ∀ x ∈ S, chartValue O (pointAt hincl a ℓ x) C.P.d ≠ 0) :
    Evaluation C Λ S where
  u x := chartValue O (pointAt hincl a ℓ x)
  emb := algebraMap k ℂ
  scalars x := chartValue_comp O _
  periodic m x := by rw [pointAt, pointAt, hper]
  unit := hd
  holo r x hx := analyticAt_chartValue hincl a ℓ O hS hin r hx

/-- The evaluation is the chart value at the transported absolute point. -/
theorem evaluation_u (hper) (hS : IsOpen S) (hin) (hd) (x : Space g) :
    (evaluation hincl a ℓ C (Λ := Λ) hper hS hin hd).u x =
      chartValue O (pointAt hincl a ℓ x) := rfl

/-- The evaluation is over the complex embedding of `k` of the point,
whatever the embedding along which `C` was translated. -/
theorem evaluation_emb (hper) (hS : IsOpen S) (hin) (hd) :
    (evaluation hincl a ℓ C (Λ := Λ) hper hS hin hd).emb = algebraMap k ℂ := rfl

/-- On `S`, the evaluation is a point of the chart at the transported
absolute point (`Chart.exists_point_iff`). -/
theorem evaluation_point (hper) (hS : IsOpen S) (hin) (hd) {x : Space g} (hx : x ∈ S) :
    ∃ f : O.R →ₐ[k] ℂ, O.point f = pointAt hincl a ℓ x ∧
      (evaluation hincl a ℓ C (Λ := Λ) hper hS hin hd).u x = f.toRingHom := by
  obtain ⟨f, hf⟩ := (O.exists_point_iff _).mpr (hin x hx)
  exact ⟨f, hf, by rw [evaluation_u, ← hf, chartValue_point]⟩

variable {hincl a ℓ C} in
/-- An evaluation that is the chart value at the transported absolute
point on `S` is over the complex embedding `algebraMap k ℂ` of `k`,
as soon as `S` has a point. -/
theorem Evaluation.emb_of_chartValue (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl a ℓ v)) :
    ev.emb = algebraMap k ℂ := by
  rw [← ev.scalars x₀, hE x₀ hx, chartValue_comp]

end Evaluation

end

end SectionConjecture.LogBound.TraceCharts
