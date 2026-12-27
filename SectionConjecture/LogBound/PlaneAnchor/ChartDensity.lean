import SectionConjecture.LogBound.PlaneAnchor.ChartFace
import SectionConjecture.LogBound.PlaneAnchor.NodeDensity

/-!
# Plane densities in a family of nodal charts

The chart equation has leading unit one. The numerator is read in the original
plane coordinates and the vertical Jacobian in the new coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {C : Chart S G} {g : G}
  {B : (S × G × ℂ) × ℂ × ℂ → ℂ}

/-- The coefficient of the plane differential in the logarithmic node coordinate. -/
def Chart.density (C : Chart S G) (B : (S × G × ℂ) × ℂ × ℂ → ℂ) :
    (S × G × ℂ) × ℂ × ℂ → ℂ :=
  Node.density (fun t => B (t.1, C.xy t)) (fun t => (C.xy t).1)
    (fun t => (C.xy t).2) (fun _ => 1)

/-- An analytic numerator yields an analytic coefficient at the centre of the chart. -/
theorem Chart.At.analyticAt_density (hc : C.At F p a g)
    (hb : AnalyticAt ℂ B ((p, g, 0), a p)) :
    AnalyticAt ℂ (C.density B) ((p, g, 0), 0) := by
  have he : C.xy ((p, g, 0), 0) = a p := hc.face.self_of_nhds.1
  have ht : AnalyticAt ℂ (fun t => B (t.1, C.xy t)) ((p, g, 0), 0) :=
    hb.comp_of_eq (analyticAt_fst.prod hc.inverse) (by simp [he])
  exact Node.analyticAt_density ht (analyticAt_fst.comp hc.inverse)
    (analyticAt_snd.comp hc.inverse) analyticAt_const one_ne_zero

/-- The plane equation in the form used by the crossing formula, with leading unit one. -/
theorem Chart.At.traverse_equation (hc : C.At F p a g) :
    ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ)),
      F.equation (t.1, (C.xy t).1, (C.xy t).2) =
        1 * (t.2.1 * t.2.2 - t.1.2.2 * C.h t.1) := by
  simpa only [Prod.mk.eta, one_mul] using hc.equation

private lemma density_eval {t : (S × G × ℂ) × ℂ × ℂ}
    (ht : AnalyticAt ℂ C.xy t) :
    C.density B t = B (t.1, C.xy t) *
      ((fderiv ℂ C.xy t (0, 1, 0)).1 * (fderiv ℂ C.xy t (0, 0, 1)).2 -
       (fderiv ℂ C.xy t (0, 0, 1)).1 * (fderiv ℂ C.xy t (0, 1, 0)).2) := by
  have hd := ht.differentiableAt.hasFDerivAt
  rw [Chart.density, Node.density, div_one, jacobian, hd.fst.fderiv, hd.snd.fderiv]
  rfl

/-- If the numerator agrees on the central face, so does the density of the pulled-back form. -/
theorem Charts.density_face (A : Charts F p a) (g : G)
    (hb : ∀ᶠ t in 𝓝 ((p, g), a p),
      B ((t.1.1, t.1.2, 0), t.2) = B ((t.1.1, 0, 0), t.2)) :
    ∀ᶠ t in 𝓝 ((p, g), (0 : ℂ × ℂ)),
      (A.chart g).density B ((t.1.1, t.1.2, 0), t.2) =
        (A.chart 0).density B ((t.1.1, 0, 0), t.2) := by
  have ht : Tendsto (fun t : (S × G) × ℂ × ℂ => ((t.1.1, t.1.2, (0 : ℂ)), t.2))
      (𝓝 ((p, g), 0)) (𝓝 ((p, g, 0), 0)) :=
    ((continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_const)).prodMk
      continuousAt_snd).tendsto
  have ht₀ : Tendsto (fun t : (S × G) × ℂ × ℂ => ((t.1.1, (0 : G), (0 : ℂ)), t.2))
      (𝓝 ((p, g), 0)) (𝓝 ((p, 0, 0), 0)) :=
    (continuousAt_fst.fst.tendsto.prodMk_nhds tendsto_const_nhds).prodMk_nhds
      continuousAt_snd.tendsto
  have hy := (A.valid g).inverse.continuousAt.tendsto.comp ht
  have he : (A.chart g).xy ((p, g, 0), 0) = a p := (A.valid g).face.self_of_nhds.1
  rw [he] at hy
  filter_upwards [A.inverse g, A.inverse_vertical g,
    ht.eventually (A.valid g).inverse.eventually_analyticAt,
    ht₀.eventually (A.valid 0).inverse.eventually_analyticAt,
    (continuousAt_fst.tendsto.prodMk_nhds hy).eventually hb] with t hi hd hg h₀ hn
  change B ((t.1.1, t.1.2, 0), (A.chart g).xy ((t.1.1, t.1.2, 0), t.2)) =
    B ((t.1.1, 0, 0), (A.chart g).xy ((t.1.1, t.1.2, 0), t.2)) at hn
  rw [density_eval hg, density_eval h₀, hn, hi, hd (1, 0), hd (0, 1)]

end SectionConjecture.LogBound.PlaneAnchor.Node
