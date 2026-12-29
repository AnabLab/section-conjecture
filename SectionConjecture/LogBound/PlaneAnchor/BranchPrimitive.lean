import SectionConjecture.LogBound.PlaneAnchor.ExactAxes
import SectionConjecture.LogBound.PlaneAnchor.PlanePartials
import SectionConjecture.LogBound.PlaneAnchor.ReadingOrigin
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# A polynomial differential across the two branches of a node

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Only the specified
linear combination of the columns has zero residue. On each branch the
same combination of the split primitives has derivative P dx + Q dy.
This identifies the central crossing without requiring a global primitive.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Metric Topology MvPolynomial

/-- Coefficient of the polynomial differential pulled back along a plane arc. -/
def branchForm (P Q : MvPolynomial (Fin 2) ℂ) (γ : ℂ → ℂ × ℂ) (z : ℂ) : ℂ :=
  eval ![(γ z).1, (γ z).2] P * deriv (fun t => (γ t).1) z +
  eval ![(γ z).1, (γ z).2] Q * deriv (fun t => (γ t).2) z

private theorem analytic_branchForm (P Q : MvPolynomial (Fin 2) ℂ)
    {γ : ℂ → ℂ × ℂ} {z₀ : ℂ} (h : AnalyticAt ℂ γ z₀) :
    AnalyticAt ℂ (branchForm P Q γ) z₀ := by
  have hx : AnalyticAt ℂ (fun z => (γ z).1) z₀ := analyticAt_fst.comp h
  have hy : AnalyticAt ℂ (fun z => (γ z).2) z₀ := analyticAt_snd.comp h
  let e (z : ℂ) := ![(γ z).1, (γ z).2]
  have he (i : Fin 2) : AnalyticAt ℂ (fun z => e z i) z₀ := by
    fin_cases i
    · exact hx
    · exact hy
  have ha (f : MvPolynomial (Fin 2) ℂ) : AnalyticAt ℂ (fun z => eval (e z) f) z₀ := by
    simpa only [aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (f := e) he f
  exact ((ha P).mul hx.deriv).add ((ha Q).mul hy.deriv)

private theorem extend_branch_deriv {U b : ℂ → ℂ}
    (hu : AnalyticAt ℂ U 0) (hb : AnalyticAt ℂ b 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → HasDerivAt U (b z) z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt U (b z) z := by
  have he : deriv U 0 = b 0 := by
    refine tendsto_nhds_unique
      (hu.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      ((hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [eventually_nhdsWithin_iff.mpr h]
      with z hz using hz.deriv.symm
  filter_upwards [h] with z hz
  obtain rfl | hn := eq_or_ne z 0
  · exact hu.differentiableAt.hasDerivAt.congr_deriv he
  · exact hz hn

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [Fintype J]
    {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {C : Chart S G} {g : G}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {f P Q D : MvPolynomial (Fin 2) ℂ}

set_option maxHeartbeats 400000 in
/-- The logarithmic density on the first axis is the coordinate times
the ordinary pullback, even where the coordinate vanishes. -/
theorem Chart.At.branch_density (hc : C.At F p a g) (hf : F.Nodal p a)
    (he : ∀ z : ℂ × ℂ, F.equation ((p,g,0), z) = eval ![z.1, z.2] f)
    (hb : ∀ z : ℂ × ℂ, (∑ j, B j ((p,g,0), z) * w j) =
      eval ![z.1, z.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (∑ j, C.density (B j) ((p,g,0), z, 0) * w j) =
      z * branchForm P Q (fun t => C.xy ((p,g,0), t, 0)) z := by
  have ht : Tendsto (fun r : ℂ => ((p,g,(0 : ℂ)), r, (0 : ℂ))) (𝓝 0)
      (𝓝 ((p,g,0), 0)) := (ExactAxes.analyticAt_axis (p,g,0) 0).continuousAt.tendsto
  filter_upwards [ht.eventually (hc.crossingAt hf)] with z hz
  let t := ((p,g,(0 : ℂ)), z, (0 : ℂ))
  let X := fun s => (C.xy s).1
  let Y := fun s => (C.xy s).2
  let e := ![(C.xy t).1, (C.xy t).2]
  have h0 : eval e f = 0 := by
    change eval ![(C.xy t).1, (C.xy t).2] f = 0
    rw [← he (C.xy t)]
    simpa using hz.equation.self_of_nhds
  have hgrad : fderiv ℂ F.equation ((p,g,0), C.xy t) (0,1,0) = eval e (pderiv 0 f) ∧
      fderiv ℂ F.equation ((p,g,0), C.xy t) (0,0,1) = eval e (pderiv 1 f) :=
    PlaneTest.plane_partials (RingHom.id ℂ) f hz.plane (Eventually.of_forall he)
  obtain ⟨dx, dy⟩ := vertical_tangent (x := X) (y := Y) (b := fun _ => 1)
    (w := fun s => s.2.2 * C.h s) (p := eval e (pderiv 1 f)) (q := -eval e (pderiv 0 f))
    hz.inverse.fst hz.inverse.snd (differentiableAt_const 1) hz.plane hz.equation
    (by simp) hgrad.2.symm (congrArg Neg.neg hgrad.1.symm) one_ne_zero
  have hd : ((0, z, -0) : (S × G × ℂ) × ℂ × ℂ) = z • (0, 1, 0) := by
    simp [Prod.smul_mk]
  simp only [hd, map_smul, smul_eq_mul, div_one] at dx dy
  have hl : HasDerivAt (fun r : ℂ => ((p,g,(0 : ℂ)), r, (0 : ℂ))) (0, 1, 0) z :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id z).prodMk (hasDerivAt_const _ _))
  have hX : HasDerivAt (fun r => (C.xy ((p,g,0), r, 0)).1)
      (fderiv ℂ X t (0,1,0)) z := hz.inverse.fst.hasFDerivAt.comp_hasDerivAt_of_eq (l := X) z hl rfl
  have hY : HasDerivAt (fun r => (C.xy ((p,g,0), r, 0)).2)
      (fderiv ℂ Y t (0,1,0)) z := hz.inverse.snd.hasFDerivAt.comp_hasDerivAt_of_eq (l := Y) z hl rfl
  have hdens : (∑ j, C.density (B j) t * w j) =
      eval e (P * pderiv 1 f - Q * pderiv 0 f + D * f) * jacobian X Y t := by
    change _ = eval ![(C.xy t).1, (C.xy t).2] (P * pderiv 1 f - Q * pderiv 0 f + D * f) * _
    rw [← hb (C.xy t), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Chart.density, Node.density, div_one, mul_right_comm]
  rw [hdens, map_add, map_sub, map_mul, map_mul, map_mul, h0, mul_zero, add_zero,
    branchForm, hX.deriv, hY.deriv]
  change (eval e P * eval e (pderiv 1 f) - eval e Q * eval e (pderiv 0 f)) * jacobian X Y t =
    z * (eval e P * fderiv ℂ X t (0,1,0) + eval e Q * fderiv ℂ Y t (0,1,0))
  change z * fderiv ℂ X t (0,1,0) = eval e (pderiv 1 f) * jacobian X Y t at dx
  change z * fderiv ℂ Y t (0,1,0) = -eval e (pderiv 0 f) * jacobian X Y t at dy
  linear_combination -(eval e P) * dx - (eval e Q) * dy

variable [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]

set_option maxHeartbeats 400000 in
/-- The two branch primitives and the weighted crossing. Each original
column may have a nonzero residue. The bound works for every reading
and every choice of logarithm with sufficiently small cuts. -/
theorem Chart.At.branch_primitive (hc : C.At F p a g) (hf : F.Nodal p a)
    (he : ∀ z : ℂ × ℂ, F.equation ((p,g,0), z) = eval ![z.1, z.2] f)
    (hb : ∀ z : ℂ × ℂ, (∑ j, B j ((p,g,0), z) * w j) =
      eval ![z.1, z.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f))
    (d : ∀ j, Split (pulled (parameterEquiv (S × G × ℂ)) (p,g,0) (C.density (B j)))) :
    ∃ (r : ℝ) (U V : ℂ → ℂ), 0 < r ∧
      (∀ z : ℂ, ‖z‖ < r →
        HasDerivAt U (branchForm P Q (fun t => C.xy ((p,g,0), t, 0)) z) z ∧
        HasDerivAt V (branchForm P Q (fun t => C.xy ((p,g,0), 0, t)) z) z) ∧
      ∀ {u v c : ℂ}, ‖u‖ < r → ‖v‖ < r → ∀ R : Reading C p g B u v c,
        (∑ j, R.slope j (p,g,0) * w j) = 0 ∧
        (∑ j, R.finitePart j (p,g,0) * w j) = (U 0 - U u) + (V v - V 0) := by
  let U (z : ℂ) := ∑ j, (d j).Q (0,z,0) * w j
  let V (z : ℂ) := ∑ j, (d j).Q (0,0,z) * w j
  have hu : AnalyticAt ℂ U 0 := by
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact (((d j).prim 0 (mem_ball_self (d j).pos)).comp_of_eq
      (f := fun z : ℂ => (0,z,0))
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl).mul analyticAt_const
  have hv : AnalyticAt ℂ V 0 := by
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact (((d j).prim 0 (mem_ball_self (d j).pos)).comp_of_eq
      (f := fun z : ℂ => (0,0,z))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).mul analyticAt_const
  have box : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, ‖z‖ < (d j).r :=
    eventually_all.mpr fun j =>
      (continuous_norm.tendsto (0 : ℂ)).eventually (eventually_lt_nhds (by simpa using (d j).pos))
  have axis := hc.branch_density (B := B) (w := w) hf he hb
  have axis' := hc.swap.branch_density (B := B) (w := w) hf he hb
  have hA : (∑ j, (d j).A (0,0) * w j) = 0 := by
    refine Eq.trans (b := ∑ j, C.density (B j) ((p,g,0), 0, 0) * w j) ?_
      (by simpa only [zero_mul] using axis.self_of_nhds)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [collar_residue (p := 0) (d j).eqn (by simpa using (d j).pos)]
    simp only [pulled, map_zero, add_zero]
  have hγ : AnalyticAt ℂ (fun z : ℂ => C.xy ((p,g,0), z, 0)) 0 :=
    hc.inverse.comp_of_eq (ExactAxes.analyticAt_axis (p,g,0) 0) rfl
  have hγ' : AnalyticAt ℂ (fun z : ℂ => C.xy ((p,g,0), 0, z)) 0 :=
    hc.swap.inverse.comp_of_eq (ExactAxes.analyticAt_axis (p,g,0) 0) rfl
  have du : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt U (branchForm P Q (fun t => C.xy ((p,g,0), t, 0)) z) z := by
    refine extend_branch_deriv hu (analytic_branchForm P Q hγ) ?_
    filter_upwards [axis, box] with z hz hbox hn
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (collar_deriv_u (p := 0) (d j).prim.differentiableOn (d j).eqn
        (by simpa using (d j).pos) (hbox j) hn).mul_const (w j)
    refine h.congr_deriv ?_
    simp only [pulled, map_zero, add_zero, div_mul_eq_mul_div, ← Finset.sum_div,
      sub_mul, Finset.sum_sub_distrib, hA, sub_zero, hz, mul_div_cancel_left₀ _ hn]
  have dv : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt V (branchForm P Q (fun t => C.xy ((p,g,0), 0, t)) z) z := by
    have ht : Tendsto (fun z : ℂ => ((p,g,(0 : ℂ)), (0 : ℂ), z)) (𝓝 0)
        (𝓝 ((p,g,0), 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    refine extend_branch_deriv hv (analytic_branchForm P Q hγ') ?_
    filter_upwards [axis', box, ht.eventually hc.inverse.eventually_analyticAt]
      with z hz hbox ha hn
    have hs : -(∑ j, C.density (B j) ((p,g,0), 0, z) * w j) =
        z * branchForm P Q (fun t => C.xy ((p,g,0), 0, t)) z := by
      refine Eq.trans (b := ∑ j, C.swap.density (B j) ((p,g,0), z, 0) * w j) ?_ hz
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [C.swap_density (B j) (t := ((p,g,0), z, 0)) ha.differentiableAt, neg_mul]
      rfl
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (collar_deriv_v (p := 0) (d j).prim.differentiableOn (d j).eqn
        (by simpa using (d j).pos) (hbox j) hn).mul_const (w j)
    refine h.congr_deriv ?_
    simp only [pulled, map_zero, add_zero, div_mul_eq_mul_div, ← Finset.sum_div,
      sub_mul, Finset.sum_sub_distrib, hA, zero_sub, hs, mul_div_cancel_left₀ _ hn]
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (box.and (du.and dv))
  refine ⟨r, U, V, hr, fun z hz => (h z (mem_ball_zero_iff.mpr hz)).2, ?_⟩
  intro u v c bu bv R
  have hR (j : J) := R.origin hc.unit j (d j)
    ((h u (mem_ball_zero_iff.mpr bu)).1 j) ((h v (mem_ball_zero_iff.mpr bv)).1 j)
  constructor
  · simp only [fun j => (hR j).2, Split.slope, mul_assoc, ← Finset.mul_sum, hA, mul_zero]
  · simp only [fun j => (hR j).1, Split.finitePart_zero, sub_mul, add_mul, mul_assoc,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hA, mul_zero, zero_add]
    change V v - U u = _
    rw [show U 0 = V 0 from rfl]
    ring

open MeasureTheory Set

/-- Evaluate the ordinary return integral on one branch, in either
orientation. Coordinate agreement is needed only in the interior. -/
theorem branch_integral {γ : ℂ → ℂ × ℂ} {U : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hγ : AnalyticOnNhd ℂ γ (ball c r))
    (hU : ∀ z : ℂ, z ∈ ball c r → HasDerivAt U (branchForm P Q γ z) z)
    {l b : ℝ} {ξ : ℝ → ℂ} (hc : ContDiffOn ℝ 1 ξ (uIcc l b))
    (hm : MapsTo ξ (uIcc l b) (ball c r)) {xy : ℝ → Fin 2 → ℂ}
    (he : ∀ t ∈ uIoo l b, xy t = ![(γ (ξ t)).1, (γ (ξ t)).2]) :
    let H := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable H volume l b ∧ (∫ t in l..b, H t) = U (ξ b) - U (ξ l) := by
  intro H
  obtain rfl | hn := eq_or_ne l b
  · simp
  let G := fun t => branchForm P Q γ (ξ t) * derivWithin ξ (uIcc l b) t
  have hb : ContinuousOn (branchForm P Q γ) (ball c r) :=
    fun z hz => (analytic_branchForm P Q (hγ z hz)).continuousAt.continuousWithinAt
  have hu : ContinuousOn U (ball c r) :=
    HasDerivAt.continuousOn fun z hz => hU z hz
  have hi : IntervalIntegrable G volume l b :=
    ((hb.comp hc.continuousOn hm).mul
      (hc.continuousOn_derivWithin (uniqueDiffOn_uIcc hn) le_rfl)).intervalIntegrable
  have hd (t : ℝ) (ht : t ∈ uIoo l b) :
      HasDerivAt ξ (derivWithin ξ (uIcc l b) t) t :=
    (hc.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have eq : EqOn H G (uIoo l b) := by
    intro t ht
    have ha := hγ _ (hm (Ioo_subset_Icc_self ht))
    have hx : HasDerivAt (fun s => xy s 0)
        (deriv (fun z => (γ z).1) (ξ t) * derivWithin ξ (uIcc l b) t) t := by
      refine (ha.differentiableAt.fst.hasDerivAt.comp t (hd t ht)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact congrFun (he s hs) 0
    have hy : HasDerivAt (fun s => xy s 1)
        (deriv (fun z => (γ z).2) (ξ t) * derivWithin ξ (uIcc l b) t) t := by
      refine (ha.differentiableAt.snd.hasDerivAt.comp t (hd t ht)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact congrFun (he s hs) 1
    simp only [H, G, branchForm, he t ht, hx.deriv, hy.deriv, add_mul, mul_assoc]
  refine ⟨hi.congr_uIoo eq.symm, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo eq]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (hu.comp hc.continuousOn hm) ?_ hi
  intro t ht
  exact ((hU _ (hm (Ioo_subset_Icc_self ht))).comp t
    (hd t ht)).hasDerivWithinAt

end SectionConjecture.LogBound.PlaneAnchor.Node
