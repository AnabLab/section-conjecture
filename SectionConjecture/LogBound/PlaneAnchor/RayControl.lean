import SectionConjecture.LogBound.PlaneAnchor.ModelMap

/-!
# Uniform control of the moving boxes on straight rays

Keep the free coefficients fixed. All sufficiently short straight rays
stay in the product domain, with the same choice of cuts at every time.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts

open Filter Topology Set
open scoped unitInterval

variable {S G E : Type} [NormedAddCommGroup S] [NormedAddCommGroup G]
    {p : S} {g : G} {V : Set (S × G × ℂ)} {w : ℂ}

/-- If the centre is interior, the whole closed ray stays in the same set. -/
theorem eventually_rayParameter_mem (hV : (p, g, (0 : ℂ)) ∈ interior V) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t, rayParameter p g w t ∈ V := by
  have hc : ContinuousAt (fun z : ℂ => (p, g, z)) 0 := by fun_prop
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), (p, g, z) ∈ V :=
    hc.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hV)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, fun w hw t => hb ((t : ℂ) * w) ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢
  rw [norm_mul, Complex.norm_of_nonneg t.prop.1]
  exact (mul_le_of_le_one_left (norm_nonneg w) t.prop.2).trans_lt hw

variable [NormedSpace ℂ S] [NormedSpace ℂ G]
    {F : Pencil S G} {A : E → Chart S G} {U K : Set (S × G × ℂ)}
    {r : ℝ} {u v : E → ℂ} (H : Cuts F A U K r u v)

/-- The actual smoothing unit along the ray, without a choice of logarithm. -/
def rayUnit (e : E) (hk : ∀ t, rayParameter p g w t ∈ K) : C(I, ℂ) :=
  ⟨fun t => (A e).h (rayParameter p g w t),
    (H.windows.continuousOn e).comp_continuous (rayParameter p g w).continuous
      (fun t => H.sub (hk t))⟩

@[simp] theorem rayUnit_apply (e : E) (hk : ∀ t, rayParameter p g w t ∈ K) (t : I) :
    H.rayUnit e hk t = (A e).h (rayParameter p g w t) := rfl

include H in
/-- The input to the analytic unit bound with the free coefficients fixed. -/
theorem ray_unit_input (e : E) (h₀ : (p, g, (0 : ℂ)) ∈ K) :
    AnalyticAt ℂ (fun y : S × ℂ => (A e).h (y.1, g, y.2)) (p, 0) ∧
      (A e).h (p, g, 0) ≠ 0 := by
  have hi : AnalyticAt ℂ (fun y : S × ℂ => (y.1, g, y.2)) (p, 0) :=
    analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  exact ⟨(H.windows.analytic e _ (H.sub h₀)).comp_of_eq hi rfl,
    H.windows.nonzero e _ (H.sub h₀)⟩

/-- Apply the analytic estimate `ray_unit_bound` at every edge. One
neighbourhood of zero works for the exterior and all the closed boxes. -/
theorem ray_control [Finite E] (hV : (p, g, (0 : ℂ)) ∈ interior V) (sub : V ⊆ K)
    (bound : ∀ {J : S × ℂ → ℂ}, AnalyticAt ℂ J (p, 0) → J (p, 0) ≠ 0 →
      ∀ᶠ y : S × ℂ in 𝓝 (p, 0), ∃ (f : C(I, ℂ)) (L : ℝ), 0 ≤ L ∧
        (∀ t : I, f t = J (y.1, (t : ℂ) * y.2)) ∧ (∀ t, 2 * L < ‖f t‖) ∧
        ∀ s t : I, ‖f s - f t‖ ≤ L * |(s : ℝ) - (t : ℝ)|) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∃ hv : (∀ t, rayParameter p g w t ∈ V), ∀ e,
      let f := H.rayUnit e (fun t => sub (hv t))
      (∃ L : ℝ, 0 ≤ L ∧ (∀ t, 2 * L < ‖f t‖) ∧
        ∀ s t : I, ‖f s - f t‖ ≤ L * |(s : ℝ) - (t : ℝ)|) ∧
      ContractibleSpace (radialUnit w 1 ‖u e‖ ‖v e‖ f) := by
  have small : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ e, ∃ (f : C(I, ℂ)) (L : ℝ), 0 ≤ L ∧
      (∀ t, f t = (A e).h (rayParameter p g w t)) ∧ (∀ t, 2 * L < ‖f t‖) ∧
      ∀ s t : I, ‖f s - f t‖ ≤ L * |(s : ℝ) - (t : ℝ)| := by
    apply eventually_all.mpr
    intro e
    obtain ⟨ha, hn⟩ := H.ray_unit_input e (sub (interior_subset hV))
    have hc : ContinuousAt (fun w : ℂ => (p, w)) 0 := by fun_prop
    have hb := hc.tendsto.eventually (bound ha hn)
    exact hb
  filter_upwards [eventually_rayParameter_mem hV, small] with w hv hb
  refine ⟨hv, fun e => ?_⟩
  obtain ⟨f, L, hL, hf, low, lip⟩ := hb e
  have eq : H.rayUnit e (fun t => sub (hv t)) = f :=
    ContinuousMap.ext fun t => (hf t).symm
  subst f
  exact ⟨⟨L, hL, low, lip⟩, radialUnit_contractible w (d := 1) zero_lt_one
    (norm_pos_iff.mpr (H.left e)) (norm_pos_iff.mpr (H.right e)) _ hL low lip⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts
