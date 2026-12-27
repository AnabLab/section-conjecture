import SectionConjecture.LogBound.PlaneAnchor.DiscReadings
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Topology

/-- On any regular disc of the reference fibre, evaluate the actual
oriented chord by a primitive on the smooth locus. The derivative
hypothesis uses the rotated gradient, independently of the projection. -/
theorem Chart.value_of_exact
    {B J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {F : B × ℂ × ℂ → ℂ} {p : B} {z : ℂ × ℂ}
    {k : ℂ × ℂ →L[ℂ] ℂ} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}
    (M : Chart F A w p z k) (j : J) (H : ℂ × ℂ → ℂ)
    (exactOn : ∀ (γ : ℂ → ℂ × ℂ) (t l : ℂ), γ t ∈ M.window.domain →
      AnalyticAt ℂ γ t → (∀ᶠ r in 𝓝 t, F (p, γ r) = 0) →
      let P := fderiv ℂ F (p, γ t) (0, 0, 1)
      let Q := -fderiv ℂ F (p, γ t) (0, 1, 0)
      (P ≠ 0 ∨ Q ≠ 0) → HasDerivAt γ (P * l, Q * l) t →
      HasDerivAt (fun r => H (γ r)) (A j (p, γ t) * l) t)
    {a b : B → ℂ × ℂ} (ha : a p ∈ M.window.domain) (hb : b p ∈ M.window.domain)
    (fa : F (p, a p) = 0) (fb : F (p, b p) = 0) :
    M.value a b j p = H (b p) - H (a p) := by
  have key : ∀ t ∈ Metric.ball (k z) M.window.r, HasDerivAt (fun u =>
      H (M.disc.xy (p, u)) - primitive (k z) (M.disc.density (A j)) (p, u)) 0 t := by
    intro t ht
    have hR := M.window.regular p M.window.initial t ht
    have hd := hR.disc.differentiableAt
    obtain ⟨dx, dy⟩ := disc_tangent hd hR.plane.differentiableAt hR.equation hR.nonzero
    rw [hd.hasFDerivAt.fst.fderiv] at dx
    rw [hd.hasFDerivAt.snd.fderiv] at dy
    have hγ : HasDerivAt (fun u => M.disc.xy (p, u))
        (fderiv ℂ F (p, M.disc.xy (p, t)) (0, 0, 1) * (det k F (p, M.disc.xy (p, t)))⁻¹,
          -fderiv ℂ F (p, M.disc.xy (p, t)) (0, 1, 0) * (det k F (p, M.disc.xy (p, t)))⁻¹) t :=
      (hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t p).prodMk
        (hasDerivAt_id t))).congr_deriv (Prod.ext dx dy)
    have hPQ : fderiv ℂ F (p, M.disc.xy (p, t)) (0, 0, 1) ≠ 0 ∨
        -fderiv ℂ F (p, M.disc.xy (p, t)) (0, 1, 0) ≠ 0 := by
      by_contra! h
      exact hR.nonzero (by simp [det, h.1, neg_eq_zero.mp h.2])
    have hH := exactOn (fun u => M.disc.xy (p, u)) t _ (M.window.maps M.window.initial ht)
      (hR.disc.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hR.equation).mono
        fun _ h => h.2) hPQ hγ
    exact (hH.sub (hasDerivAt_primitive (M.family.regular j) (Metric.mem_ball_self M.family.pos)
      (Metric.ball_subset_ball M.small ht))).congr_deriv (sub_self _)
  have hc := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun t ht => (key t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (key t ht).deriv) ha.2 hb.2
  rw [M.window.unique p M.window.initial _ ha.1 fa,
    M.window.unique p M.window.initial _ hb.1 fb] at hc
  unfold Chart.value
  linear_combination hc

end SectionConjecture.LogBound.PlaneAnchor.Arc
