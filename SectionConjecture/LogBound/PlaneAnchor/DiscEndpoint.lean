import SectionConjecture.LogBound.PlaneAnchor.LocalIntegrals
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Straight arcs in regular discs

Choose the coordinate disc before choosing either endpoint. A germ of
agreement on the face suffices to compare the endpoint terms throughout
the intersection of two such discs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Set Filter Metric Topology

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : Y} {c : ℂ} {f : Y × ℂ → ℂ}

/-- One disc works for every pair of moving endpoints initially in its interior. -/
theorem disc_endpoint [FiniteDimensional ℂ Y] (hf : AnalyticAt ℂ f (p, c)) (w : Y → ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b : Y → ℂ, AnalyticAt ℂ a p → AnalyticAt ℂ b p →
      a p ∈ ball c r → b p ∈ ball c r →
      Expansion p w (fun y _ t => f (y, a y + (t : ℂ) * (b y - a y)) * (b y - a y))
        (fun y => primitive c f (y, b y) - primitive c f (y, a y)) 0 := by
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  have h : AnalyticOnNhd ℂ f (ball p r ×ˢ ball c r) := by
    rw [ball_prod_same]
    exact hh
  refine ⟨r, hr, ?_⟩
  intro a b ha hb h₁ h₂
  let γ (y : Y) (t : ℝ) := a y + (t : ℂ) * (b y - a y)
  have hγ : ∀ᶠ y in 𝓝 p,
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (γ y) (b y - a y) t) ∧
      ContinuousOn (fun _ : ℝ => b y - a y) (Icc 0 1) ∧ MapsTo (γ y) (Icc 0 1) (ball c r) := by
    filter_upwards [ha.continuousAt.eventually (isOpen_ball.eventually_mem h₁),
      hb.continuousAt.eventually (isOpen_ball.eventually_mem h₂)] with y hy₁ hy₂
    refine ⟨?_, continuousOn_const, ?_⟩
    · intro t _
      simpa [γ] using (((hasDerivAt_id t).ofReal_comp.mul_const (b y - a y)).const_add (a y))
    · intro t ht
      have hm := (convex_ball c r).segment_subset hy₁ hy₂ (lineMap_mem_segment ℝ (a y) (b y) ht)
      simpa only [γ, AffineMap.lineMap_apply_module', Complex.real_smul, add_comm] using hm
  have e₀ (y : Y) : γ y 0 = a y := by simp [γ]
  have e₁ (y : Y) : γ y 1 = b y := by simp [γ]
  have h₀ : AnalyticAt ℂ (fun y => γ y 0) p := by simpa only [e₀] using ha
  have h₁' : AnalyticAt ℂ (fun y => γ y 1) p := by simpa only [e₁] using hb
  simpa only [e₀, e₁] using Expansion.arc (w := w) (γ := γ) (v := fun y _ => b y - a y)
    isOpen_ball (mem_ball_self hr) h h₀ h₁' hγ

/-- If two restricted coefficients agree as germs at a point of the common
disc, their endpoint differences agree near the given face parameter. -/
theorem primitive_face_germ {X Z : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {x : X} {i : X → Y} {j : X → Z}
    {g : Z × ℂ → ℂ} {U : Set Y} {V : Set Z} {r s : ℝ} {d : ℂ}
    {a b a' b' : X → ℂ}
    (hf : AnalyticOnNhd ℂ f (U ×ˢ ball c r)) (hg : AnalyticOnNhd ℂ g (V ×ˢ ball c s))
    (hi : ∀ᶠ t in 𝓝 x, i t ∈ U) (hj : ∀ᶠ t in 𝓝 x, j t ∈ V)
    (hd : d ∈ ball c (min r s))
    (he : ∀ᶠ t in 𝓝 (x, d), f (i t.1, t.2) = g (j t.1, t.2))
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (h₁ : a x ∈ ball c (min r s)) (h₂ : b x ∈ ball c (min r s))
    (ea : a =ᶠ[𝓝 x] a') (eb : b =ᶠ[𝓝 x] b') :
    ∀ᶠ t in 𝓝 x, primitive c f (i t, b t) - primitive c f (i t, a t) =
      primitive c g (j t, b' t) - primitive c g (j t, a' t) := by
  obtain ⟨W, hW, D, hD, eq⟩ := mem_nhds_prod_iff.mp he
  filter_upwards [hW, hi, hj, ea, eb, ha.eventually (isOpen_ball.eventually_mem h₁),
    hb.eventually (isOpen_ball.eventually_mem h₂)] with t ht hi' hj' eat ebt hat hbt
  have h : (fun z => f (i t, z)) =ᶠ[𝓝 d] fun z => g (j t, z) := by
    filter_upwards [hD] with z hz
    exact eq (a := (t, z)) ⟨ht, hz⟩
  have hf' : AnalyticOnNhd ℂ (fun z => f (i t, z)) (ball c (min r s)) :=
    fun _ hz => (hf _ ⟨hi', ball_subset_ball (min_le_left r s) hz⟩).comp
      (analyticAt_const.prod analyticAt_id)
  have hg' : AnalyticOnNhd ℂ (fun z => g (j t, z)) (ball c (min r s)) :=
    fun _ hz => (hg _ ⟨hj', ball_subset_ball (min_le_right r s) hz⟩).comp
      (analyticAt_const.prod analyticAt_id)
  have hall := hf'.eqOn_of_preconnected_of_eventuallyEq hg' (convex_ball ..).isPreconnected hd h
  exact primitive_face hat hbt eat ebt (fun _ hz => hall hz)

end SectionConjecture.LogBound.PlaneAnchor.Arc
