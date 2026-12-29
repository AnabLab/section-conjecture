import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Restricting implicit plane coordinates to an atlas over the base

C2 step 5 of the plan on issue #2721. Near each centre, an affine chart of the total family of plane
curves takes values in the zero set of an equation `F`, and `(G, F)` are vertical coordinates with
an analytic local inverse. Setting `F = 0` in that inverse gives a chart of the family by the base
and the prescribed coordinate `G`. The transition maps are complex analytic, hence `C¹` over `ℝ`.

* `PlaneAtlas.exists_chart_of_eventually`: two maps that are continuous and mutually inverse near a
  point restrict to an open partial homeomorphism with prescribed good loci.
* `PlaneAtlas.exists_plane_chart`: the chart `(base, G)` at one centre.
* `plane_atlas`: the atlas and its transition maps.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Filter Set Topology

namespace PlaneAtlas

/-- Two maps `P` and `Q` that are continuous and mutually inverse near `x` and near `P x`
restrict to an open partial homeomorphism around `x`. Its source and its target can be taken inside
any neighbourhoods `{y | r y}` of `x` and `{v | s v}` of `P x`. -/
theorem exists_chart_of_eventually {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (P : X → Y) (Q : Y → X) (x : X) {r : X → Prop} {s : Y → Prop}
    (hP : ∀ᶠ y in 𝓝 x, ContinuousAt P y ∧ Q (P y) = y)
    (hQ : ∀ᶠ v in 𝓝 (P x), ContinuousAt Q v ∧ P (Q v) = v)
    (hr : ∀ᶠ y in 𝓝 x, r y) (hs : ∀ᶠ v in 𝓝 (P x), s v) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ (∀ y, e y = P y) ∧ (∀ v, e.symm v = Q v) ∧
      (∀ y ∈ e.source, r y) ∧ ∀ v ∈ e.target, s v := by
  obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.1 (hP.and hr)
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hQ.and hs)
  have hPS : ContinuousOn P S := fun y hy => (hS y hy).1.1.continuousWithinAt
  have hQV : ContinuousOn Q V := fun v hv => (hV v hv).1.1.continuousWithinAt
  refine ⟨{ toFun := P
            invFun := Q
            source := S ∩ P ⁻¹' V
            target := V ∩ Q ⁻¹' S
            map_source' := fun y hy => ⟨hy.2, ?_⟩
            map_target' := fun v hv => ⟨hv.2, ?_⟩
            left_inv' := fun y hy => (hS y hy.1).1.2
            right_inv' := fun v hv => (hV v hv.1).1.2
            open_source := hPS.isOpen_inter_preimage hSo hVo
            open_target := hQV.isOpen_inter_preimage hVo hSo
            continuousOn_toFun := hPS.mono inter_subset_left
            continuousOn_invFun := hQV.mono inter_subset_left },
    ⟨hxS, hxV⟩, fun _ => rfl, fun _ => rfl, fun y hy => (hS y hy.1).2, fun v hv => (hV v hv.1).2⟩
  · change Q (P y) ∈ S
    rw [(hS y hy.1).1.2]
    exact hy.1
  · change P (Q v) ∈ V
    rw [(hV v hv.1).1.2]
    exact hv.1

/-- The chart at one centre: if `(G, F)` are vertical coordinates near the ambient value of `x`,
with an analytic local inverse, then `(base, G)` is a chart of `X` near `x`, inside any prescribed
neighbourhood `U`. Its inverse is analytic in the ambient coordinates on the whole target. -/
theorem exists_plane_chart {B X : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] [TopologicalSpace X] (x : X) (U : Set X) (hu : U ∈ 𝓝 x)
    (F G : B × ℂ × ℂ → ℂ) (a : OpenPartialHomeomorph X {z : B × ℂ × ℂ // F z = 0})
    (hx : x ∈ a.source) (hg : AnalyticAt ℂ G (a x).val) (q : B × ℂ × ℂ → ℂ × ℂ)
    (hq : AnalyticAt ℂ q ((a x).val.1, G (a x).val, F (a x).val))
    (hl : ∀ᶠ u in 𝓝 (a x).val, q (u.1, G u, F u) = u.2)
    (hr : ∀ᶠ v in 𝓝 ((a x).val.1, G (a x).val, F (a x).val),
      (G (v.1, q v), F (v.1, q v)) = v.2) :
    ∃ e : OpenPartialHomeomorph X (B × ℂ), x ∈ e.source ∧
      (∀ y, e y = ((a y).val.1, G (a y).val)) ∧
      (∀ y ∈ e.source, y ∈ U ∧ y ∈ a.source ∧ AnalyticAt ℂ G (a y).val) ∧
      ∀ t ∈ e.target, AnalyticAt ℂ (fun u => (a (e.symm u)).val) t := by
  classical
  -- the ambient chart, the inverse restricted to `F = 0`, and its lift to the zero set
  set P : X → B × ℂ := fun y => ((a y).val.1, G (a y).val) with hPdef
  let A : B × ℂ → B × ℂ × ℂ := fun v => (v.1, q (v.1, v.2, 0))
  let l : B × ℂ → {z : B × ℂ × ℂ // F z = 0} := fun v => if h : F (A v) = 0 then ⟨A v, h⟩ else a x
  have hlA : ∀ v, F (A v) = 0 → (l v).val = A v := fun v h => by simp only [l, dite_eq_left h]
  have hF : F (a x).val = 0 := (a x).2
  rw [hF] at hq hr
  have hj : AnalyticAt ℂ (fun v : B × ℂ => (v.1, v.2, (0 : ℂ))) (P x) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have hA : AnalyticAt ℂ A (P x) := analyticAt_fst.prod (hq.comp_of_eq hj rfl)
  have hAx : ∀ y, q ((a y).val.1, G (a y).val, F (a y).val) = (a y).val.2 →
      A (P y) = (a y).val := fun y h => by
    rw [(a y).2] at h
    exact Prod.ext rfl h
  -- identities near the centre of the target
  have hGF : ∀ᶠ v in 𝓝 (P x), G (A v) = v.2 ∧ F (A v) = 0 := by
    have : Tendsto (fun v : B × ℂ => (v.1, v.2, (0 : ℂ))) (𝓝 (P x))
        (𝓝 ((a x).val.1, G (a x).val, 0)) := hj.continuousAt
    filter_upwards [this.eventually hr] with v hv
    exact Prod.ext_iff.1 hv
  have hlc : ∀ v, AnalyticAt ℂ A v → (∀ᶠ w in 𝓝 v, F (A w) = 0) → ContinuousAt l v := by
    intro v hv hw
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    exact hv.continuousAt.congr (hw.mono fun w h => (hlA w h).symm)
  have hAe : ∀ᶠ v in 𝓝 (P x), AnalyticAt ℂ A v := hA.eventually_analyticAt
  have hFe : ∀ᶠ v in 𝓝 (P x), ∀ᶠ w in 𝓝 v, F (A w) = 0 :=
    eventually_eventually_nhds.2 (hGF.mono fun _ h => h.2)
  have hlx : l (P x) = a x :=
    Subtype.ext ((hlA _ hGF.self_of_nhds.2).trans (hAx x hl.self_of_nhds))
  have hlt : ∀ᶠ v in 𝓝 (P x), l v ∈ a.target :=
    (hlc _ hA hFe.self_of_nhds).eventually_mem
      (a.open_target.mem_nhds (hlx ▸ a.map_source hx))
  -- identities near the centre of the source
  have hac : Tendsto (fun y => (a y).val) (𝓝 x) (𝓝 (a x).val) :=
    continuous_subtype_val.continuousAt.comp (a.continuousAt hx)
  have hsrc : ∀ᶠ y in 𝓝 x, y ∈ a.source := a.open_source.mem_nhds hx
  have hGe : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ G (a y).val := hac.eventually hg.eventually_analyticAt
  obtain ⟨e, hxe, heP, heQ, hes, het⟩ := exists_chart_of_eventually P (fun v => a.symm (l v)) x
    (r := fun y => y ∈ U ∧ y ∈ a.source ∧ AnalyticAt ℂ G (a y).val)
    (s := fun v => AnalyticAt ℂ A v ∧ ∀ᶠ w in 𝓝 v, l w ∈ a.target ∧ F (A w) = 0)
    (by
      filter_upwards [hsrc, hGe, hac.eventually hl] with y hy hGy hly
      have hc : ContinuousAt (fun y => (a y).val) y :=
        continuous_subtype_val.continuousAt.comp (a.continuousAt hy)
      refine ⟨hc.fst.prodMk (hGy.continuousAt.comp_of_eq hc rfl), ?_⟩
      have hA' := hAx y hly
      have : l (P y) = a y := Subtype.ext ((hlA _ (hA' ▸ (a y).2)).trans hA')
      change a.symm (l (P y)) = y
      rw [this, a.left_inv hy])
    (by
      filter_upwards [hAe, hFe, hlt, hGF] with v hv hFv hlv hGv
      refine ⟨(a.continuousAt_symm hlv).comp (hlc v hv hFv), ?_⟩
      simp only [hPdef, a.right_inv hlv, hlA v hGv.2, hGv.1]
      rfl)
    (Eventually.and hu (hsrc.and hGe))
    (hAe.and (hlt.and (hGF.mono fun _ h => h.2)).eventually_nhds)
  refine ⟨e, hxe, heP, hes, fun t ht => ?_⟩
  obtain ⟨hAt, hw⟩ := het t ht
  refine hAt.congr (hw.mono fun w h => ?_)
  simp only [heQ, a.right_inv h.1, hlA w h.2]

end PlaneAtlas

/-- Restrict the local inverses of the two plane coordinates (G,F) to F = 0.
The chart keeps both the base and the prescribed vertical coordinate G.
Different centres may use different ambient affine charts. -/
theorem plane_atlas {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B]
    {X ι : Type} [TopologicalSpace X] (p : X → B) (x : ι → X)
    (U : ι → Set X) (hu : ∀ i, U i ∈ 𝓝 (x i))
    (F G : ι → B × ℂ × ℂ → ℂ)
    (a : ∀ i, OpenPartialHomeomorph X {z : B × ℂ × ℂ // F i z = 0})
    (hx : ∀ i, x i ∈ (a i).source)
    (hp : ∀ i y, y ∈ (a i).source → (a i y).val.1 = p y)
    (hg : ∀ i, AnalyticAt ℂ (G i) (a i (x i)).val)
    (hinv : ∀ i,
      let z := (a i (x i)).val
      let L := fun t => (G i t, F i t)
      ∃ q : B × ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ q (z.1, L z) ∧
        (∀ᶠ u in 𝓝 z, q (u.1, L u) = u.2) ∧
        ∀ᶠ v in 𝓝 (z.1, L z), L (v.1, q v) = v.2)
    (overlap : ∀ i j y, y ∈ (a i).source → y ∈ (a j).source →
      ∃ T : B × ℂ × ℂ → B × ℂ × ℂ, AnalyticAt ℂ T (a i y).val ∧
        ∀ᶠ u in 𝓝 y, (a j u).val = T (a i u).val) :
    ∃ e : ι → OpenPartialHomeomorph X (B × ℂ),
      (∀ i, x i ∈ (e i).source ∧ (e i).source ⊆ U i ∩ (a i).source) ∧
      (∀ i y, y ∈ (e i).source → e i y = (p y, G i (a i y).val)) ∧
      (∀ i t, t ∈ (e i).target →
        AnalyticAt ℂ (fun u => (a i ((e i).symm u)).val) t) ∧
      ∀ i j y, y ∈ (e i).source → y ∈ (e j).source →
        ContDiffAt ℝ 1 (e j ∘ (e i).symm) (e i y) := by
  choose q hq hl hr using hinv
  choose e hxe he hes het using fun i => PlaneAtlas.exists_plane_chart (x i) (U i) (hu i) (F i)
    (G i) (a i) (hx i) (hg i) (q i) (hq i) (hl i) (hr i)
  refine ⟨e, fun i => ⟨hxe i, fun y hy => ⟨(hes i y hy).1, (hes i y hy).2.1⟩⟩,
    fun i y hy => by rw [he, hp i y (hes i y hy).2.1], het, fun i j y hyi hyj => ?_⟩
  obtain ⟨T, hT, hTe⟩ := overlap i j y (hes i y hyi).2.1 (hes j y hyj).2.1
  -- the first analytic inverse, followed by the ambient transition
  have hH := het i (e i y) ((e i).map_source hyi)
  have hTH : AnalyticAt ℂ (fun u => T (a i ((e i).symm u)).val) (e i y) :=
    hT.comp_of_eq hH (by rw [(e i).left_inv hyi])
  have hG : AnalyticAt ℂ (fun u => G j (T (a i ((e i).symm u)).val)) (e i y) :=
    (hes j y hyj).2.2.comp_of_eq hTH (by rw [(e i).left_inv hyi, hTe.self_of_nhds])
  have hK : AnalyticAt ℂ (e j ∘ (e i).symm) (e i y) := by
    refine ((analyticAt_fst.comp hTH).prod hG).congr ?_
    filter_upwards [((e i).tendsto_symm hyi).eventually hTe] with u hu
    simp only [Function.comp_apply, he, hu]
  exact hK.contDiffAt.restrict_scalars ℝ

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
