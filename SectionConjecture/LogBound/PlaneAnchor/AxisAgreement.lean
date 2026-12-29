import SectionConjecture.LogBound.PlaneAnchor.Quadratic

/-!
# Equality of the quadratic coefficients on a common face

The two base spaces can differ. Equality of the functions on corresponding
slices forces equality of both vertical divided differences there, since
they integrate derivatives only along the fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology Metric Set
open OAI.NumberTheory.Transcendence

variable {B C : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  {I : Type*} [TopologicalSpace I] {i₀ : I} {P : I → B} {Q : I → C}

section Vertical

variable {D E E' : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']

private theorem project_vertical {f : B × D → E} {p : B} {r : ℝ} (hr : 0 < r)
    (hf : ∀ v ∈ ball (0 : D) r, AnalyticAt ℂ f (p, v))
    {t : D} (ht : t ∈ ball (0 : D) r) (a : D) (A : E →L[ℂ] ℂ) :
    A (Analytic.divDiff f (p, t) (p, 0) (0, a)) =
      ∫ u in (0 : ℝ)..1, fderiv ℂ (fun v => A (f (p, v))) (u • t) a := by
  have seg (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : u • t ∈ ball (0 : D) r := by
    rw [uIcc_of_le zero_le_one] at hu
    simpa [AffineMap.lineMap_apply_module] using
      (convex_ball (0 : D) r).mapsTo_lineMap (mem_ball_self hr) ht hu
  have ct : ContinuousOn (fun u : ℝ => fderiv ℂ f (p, u • t)) (uIcc (0 : ℝ) 1) := by
    intro u hu
    exact ((hf _ (seg u hu)).fderiv.continuousAt.comp (f := fun v : ℝ => (p, v • t))
      (x := u) (by fun_prop)).continuousWithinAt
  have e (u : ℝ) : AffineMap.lineMap (p, (0 : D)) (p, t) u = (p, u • t) := by
    simp [AffineMap.lineMap_apply_module', Prod.mk_sub_mk, Prod.smul_mk]
  unfold Analytic.divDiff
  simp_rw [e]
  rw [ContinuousLinearMap.intervalIntegral_apply ct.intervalIntegrable,
    ← A.intervalIntegral_comp_comm
      (ct.clm_apply (continuousOn_const (c := ((0 : B), a)))).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro u hu
  have hd := A.hasFDerivAt.comp (u • t) ((hf _ (seg u hu)).differentiableAt.hasFDerivAt.comp
    (u • t) (hasFDerivAt_prodMk_right p (u • t)))
  exact (congrArg (fun l : D →L[ℂ] ℂ => l a) hd.fderiv).symm

private theorem vertical_agree {f : B × D → E} {g : C × D → E'} {J : Type}
    (A : J → E →L[ℂ] ℂ) (A' : J → E' →L[ℂ] ℂ)
    (hf : AnalyticAt ℂ f (P i₀, 0)) (hg : AnalyticAt ℂ g (Q i₀, 0))
    (hP : ContinuousAt P i₀) (hQ : ContinuousAt Q i₀)
    (h : ∀ᶠ z in 𝓝 (i₀, (0 : D)), ∀ j, A j (f (P z.1, z.2)) = A' j (g (Q z.1, z.2))) :
    ∀ᶠ z in 𝓝 (i₀, (0 : D)), ∀ a j,
      A j (Analytic.divDiff f (P z.1, z.2) (P z.1, 0) (0, a)) =
        A' j (Analytic.divDiff g (Q z.1, z.2) (Q z.1, 0) (0, a)) := by
  have p : ContinuousAt (fun z : I × D => (P z.1, z.2)) (i₀, 0) :=
    (hP.comp continuousAt_fst).prodMk continuousAt_snd
  have q : ContinuousAt (fun z : I × D => (Q z.1, z.2)) (i₀, 0) :=
    (hQ.comp continuousAt_fst).prodMk continuousAt_snd
  obtain ⟨U, hU, V, hV, hv⟩ := mem_nhds_prod_iff.mp
    ((p.eventually hf.eventually_analyticAt).and ((q.eventually hg.eventually_analyticAt).and h))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [prod_mem_nhds hU (ball_mem_nhds _ hr)] with z hz
  intro a j
  have hs (v : D) (hv' : v ∈ ball (0 : D) r) :=
    hv (show (z.1, v) ∈ U ×ˢ V from ⟨hz.1, hball hv'⟩)
  rw [project_vertical hr (fun v h' => (hs v h').1) hz.2,
    project_vertical hr (fun v h' => (hs v h').2.1) hz.2]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have hmem : u • z.2 ∈ ball (0 : D) r := by
    simpa [AffineMap.lineMap_apply_module] using
      (convex_ball (0 : D) r).mapsTo_lineMap (mem_ball_self hr) hz.2 hu
  have hfg : (fun v => A j (f (P z.1, v))) =ᶠ[𝓝 (u • z.2)] fun v => A' j (g (Q z.1, v)) :=
    (isOpen_ball.eventually_mem hmem).mono fun v hv' => (hs v hv').2.2 j
  exact congrArg (fun l : D →L[ℂ] ℂ => l a) hfg.fderiv_eq

end Vertical

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
  {F : B × ℂ × ℂ → ℂ} {G : C × ℂ × ℂ → ℂ}

/-- Joint agreement of the second vertical differences on a common face. -/
theorem second_agree (hF : AnalyticAt ℂ F (P i₀, 0)) (hG : AnalyticAt ℂ G (Q i₀, 0))
    (hP : ContinuousAt P i₀) (hQ : ContinuousAt Q i₀)
    (h : ∀ᶠ z in 𝓝 (i₀, (0 : ℂ × ℂ)), F (P z.1, z.2) = G (Q z.1, z.2)) :
    ∀ᶠ z in 𝓝 (i₀, (0 : ℂ × ℂ)), ∀ a b,
      second F (P z.1, z.2) a b = second G (Q z.1, z.2) a b := by
  have h₁ := vertical_agree (fun _ : Unit => ContinuousLinearMap.id ℂ ℂ)
    (fun _ => ContinuousLinearMap.id ℂ ℂ) hF hG hP hQ (h.mono fun _ hz _ => hz)
  exact vertical_agree (fun b : ℂ × ℂ => ContinuousLinearMap.apply ℂ ℂ ((0 : B), b))
    (fun b => ContinuousLinearMap.apply ℂ ℂ ((0 : C), b))
    (analytic_vertical_divDiff hF) (analytic_vertical_divDiff hG) hP hQ
    (h₁.mono fun _ hz b => hz b ())

/-- In particular two fixed slices with the same germ have the same coefficients. -/
theorem second_agree_slice {p : B} {q : C}
    (hF : AnalyticAt ℂ F (p, 0)) (hG : AnalyticAt ℂ G (q, 0))
    (h : (fun t => F (p, t)) =ᶠ[𝓝 0] fun t => G (q, t)) :
    ∀ᶠ t in 𝓝 (0 : ℂ × ℂ), ∀ a b, second F (p, t) a b = second G (q, t) a b := by
  have ht : Tendsto (@Prod.snd Unit (ℂ × ℂ)) (𝓝 ((), 0)) (𝓝 0) := continuous_snd.tendsto _
  have hu : Tendsto (fun t : ℂ × ℂ => ((), t)) (𝓝 0) (𝓝 ((), 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact hu.eventually (second_agree (P := fun _ : Unit => p) (Q := fun _ => q) (i₀ := ())
    hF hG continuousAt_const continuousAt_const (ht.eventually
      (show ∀ᶠ t in 𝓝 (0 : ℂ × ℂ), F (p, t) = G (q, t) from h)))

end SectionConjecture.LogBound.PlaneAnchor.Node
