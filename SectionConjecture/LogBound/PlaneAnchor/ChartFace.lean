import SectionConjecture.LogBound.PlaneAnchor.NodeChart
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Agreement of inverse charts on the central face

Use the common forward chart to identify the inverse germs, and restrict
those germs to the plane variables before differentiating.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Charts

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ}

omit [NormedSpace ℂ S] [NormedSpace ℂ G] in
private lemma face_tendsto (p : S) (g : G) :
    Tendsto (fun t : (S × G) × ℂ × ℂ => ((t.1.1, t.1.2, (0 : ℂ)), t.2))
      (𝓝 ((p, g), 0)) (𝓝 ((p, g, 0), 0)) :=
  ((continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_const)).prodMk
    continuousAt_snd).tendsto

/-- A family of local charts whose forward maps agree on the central face
already has matching inverse germs there. -/
theorem of_forward (C : G → Chart S G) (h : ∀ g, (C g).At F p a g)
    (hforward : ∀ g, ∀ᶠ t in 𝓝 ((p, g), a p),
      (C g).uv ((t.1.1, t.1.2, 0), t.2) = (C 0).uv ((t.1.1, 0, 0), t.2)) :
    Nonempty (Charts F p a) := by
  refine ⟨C, h, hforward, fun g => ?_⟩
  let y (t : (S × G) × ℂ × ℂ) := (C g).xy ((t.1.1, t.1.2, 0), t.2)
  have hy : Tendsto y (𝓝 ((p, g), 0)) (𝓝 (a p)) := by
    have he : (C g).xy ((p, g, 0), 0) = a p := (h g).face.self_of_nhds.1
    rw [← he]
    exact (h g).inverse.continuousAt.tendsto.comp (face_tendsto p g)
  have ht : Tendsto (fun t => (t.1, y t)) (𝓝 ((p, g), 0)) (𝓝 ((p, g), a p)) :=
    continuousAt_fst.tendsto.prodMk_nhds hy
  have ht₀ : Tendsto (fun t => ((t.1.1, (0 : G), (0 : ℂ)), y t))
      (𝓝 ((p, g), 0)) (𝓝 ((p, 0, 0), a p)) :=
    (continuousAt_fst.fst.tendsto.prodMk_nhds tendsto_const_nhds).prodMk_nhds hy
  filter_upwards [(face_tendsto p g).eventually (h g).right, ht.eventually (hforward g),
    ht₀.eventually (h 0).left] with t hr hf hl
  change (C g).uv ((t.1.1, t.1.2, 0), y t) = t.2 at hr
  change (C g).uv ((t.1.1, t.1.2, 0), y t) = (C 0).uv ((t.1.1, 0, 0), y t) at hf
  change (C 0).xy ((t.1.1, 0, 0), (C 0).uv ((t.1.1, 0, 0), y t)) = y t at hl
  rw [← hf, hr] at hl
  exact hl.symm

/-- The derivatives of the two inverse charts agree on every nearby plane slice. -/
theorem inverse_slice (A : Charts F p a) (g : G) :
    ∀ᶠ t in 𝓝 ((p, g), (0 : ℂ × ℂ)),
      fderiv ℂ (fun z => (A.chart g).xy ((t.1.1, t.1.2, 0), z)) t.2 =
      fderiv ℂ (fun z => (A.chart 0).xy ((t.1.1, 0, 0), z)) t.2 := by
  filter_upwards [(A.inverse g).eventually_nhds] with t ht
  apply Filter.EventuallyEq.fderiv_eq
  have hs : Tendsto (fun z => (t.1, z)) (𝓝 t.2) (𝓝 t) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact hs.eventually ht

/-- On the central face the two ambient derivatives agree in every vertical direction. -/
theorem inverse_vertical (A : Charts F p a) (g : G) :
    ∀ᶠ t in 𝓝 ((p, g), (0 : ℂ × ℂ)), ∀ v : ℂ × ℂ,
      fderiv ℂ (A.chart g).xy ((t.1.1, t.1.2, 0), t.2) (0, v) =
      fderiv ℂ (A.chart 0).xy ((t.1.1, 0, 0), t.2) (0, v) := by
  have ht₀ : Tendsto (fun t : (S × G) × ℂ × ℂ => ((t.1.1, (0 : G), (0 : ℂ)), t.2))
      (𝓝 ((p, g), 0)) (𝓝 ((p, 0, 0), 0)) :=
    (continuousAt_fst.fst.tendsto.prodMk_nhds tendsto_const_nhds).prodMk_nhds
      continuousAt_snd.tendsto
  filter_upwards [A.inverse_slice g,
    (face_tendsto p g).eventually (A.valid g).inverse.eventually_analyticAt,
    ht₀.eventually (A.valid 0).inverse.eventually_analyticAt] with t he hg h₀ v
  have dg := hg.differentiableAt.hasFDerivAt.comp t.2
    (hasFDerivAt_prodMk_right (t.1.1, t.1.2, (0 : ℂ)) t.2)
  have d₀ := h₀.differentiableAt.hasFDerivAt.comp t.2
    (hasFDerivAt_prodMk_right (t.1.1, (0 : G), (0 : ℂ)) t.2)
  exact DFunLike.congr_fun (dg.fderiv.symm.trans (he.trans d₀.fderiv)) v

end SectionConjecture.LogBound.PlaneAnchor.Node.Charts
