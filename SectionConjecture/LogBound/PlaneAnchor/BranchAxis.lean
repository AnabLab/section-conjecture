import SectionConjecture.LogBound.PlaneAnchor.SwapChart

/-!
# The distinguished branch in the inverse chart

Suppose that the first chart coordinate parametrizes a section of the central
curve. Its second chart coordinate then vanishes throughout the family.
The same section is read on the first axis of every perturbation chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {p : S} {a : S → ℂ × ℂ} {F : Pencil S G} {b : S × ℂ → ℂ × ℂ}

/-- The forward charts send the whole labelled section to the origin. -/
theorem Chart.At.origins {C : Chart S G} {g : G} (valid : C.At F p a g) :
    ∀ᶠ s in 𝓝 p, C.uv ((s,g,0), a s) = 0 := by
  have q : Tendsto (fun s : S => (s,g)) (𝓝 p) (𝓝 (p,g)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have q' : Tendsto (fun s : S => ((s,g,(0 : ℂ)),(0 : ℂ × ℂ))) (𝓝 p)
      (𝓝 ((p,g,0),0)) := (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds
        tendsto_const_nhds
  filter_upwards [q.eventually valid.face, q'.eventually valid.right] with s hs hs'
  rw [← hs.1]
  exact hs'

/-- The central axis reads the given branch as soon as the branch has the
prescribed first chart coordinate and passes through the labelled node. -/
theorem Charts.on_axis (A : Charts F p a)
    (hb : ContinuousAt b (p, 0)) (h₀ : ∀ᶠ s in 𝓝 p, b (s,0) = a s)
    (hf : ∀ᶠ t in 𝓝 (p, (0 : ℂ)), F.central (t.1, b t) = 0)
    (hu : ∀ᶠ t in 𝓝 (p, (0 : ℂ)), ((A.chart 0).uv ((t.1,0,0), b t)).1 = t.2)
    (g : G) :
    ∀ᶠ t in 𝓝 ((p,g), (0 : ℂ)), (A.chart g).xy ((t.1.1,t.1.2,0), t.2, 0) = b (t.1.1,t.2) := by
  let C := A.chart 0
  have valid : C.At F p a 0 := A.valid 0
  have hu₀ := valid.origins
  let U := fun t : S × ℂ => C.uv ((t.1,0,0), b t)
  have h : Tendsto (fun t : S × ℂ => ((t.1,(0 : G),(0 : ℂ)),b t)) (𝓝 (p,0))
      (𝓝 ((p,0,0), a p)) := by
    rw [← h₀.self_of_nhds]
    exact (continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds).prodMk_nhds hb.tendsto
  have h' : Tendsto U (𝓝 (p,0)) (𝓝 0) := by
    rw [← hu₀.self_of_nhds]
    exact valid.forward.continuousAt.tendsto.comp h
  have h'' := (continuousAt_fst.tendsto.prodMk_nhds
    (tendsto_const_nhds (x := ((0 : G), (0 : ℂ))))).prodMk_nhds h'
  have hx : ∀ᶠ t in 𝓝 (p,(0 : ℂ)), C.xy ((t.1,0,0), t.2, 0) = b t := by
    filter_upwards [h.eventually valid.left, h''.eventually valid.equation, hf, hu,
      continuousAt_fst.tendsto.eventually (h₀.and hu₀)] with t hl he ht hu' hp
    change C.xy ((t.1,0,0), U t) = b t at hl
    change F.equation ((t.1,0,0), C.xy ((t.1,0,0), U t)) =
      (U t).1 * (U t).2 - 0 * C.h (t.1,0,0) at he
    rw [hl] at he
    have hz : (U t).2 = 0 := by
      by_cases heq : t.2 = 0
      · have hbt : b t = a t.1 := by
          simpa only [← heq, Prod.mk.eta] using hp.1
        simp only [U, hbt, hp.2, Prod.snd_zero]
      · have hne : (U t).1 ≠ 0 := ne_of_eq_of_ne hu' heq
        have hm : (U t).1 * (U t).2 = 0 := by
          simpa [Pencil.equation, ht] using he.symm
        exact (mul_eq_zero.mp hm).resolve_left hne
    have hU : U t = (t.2,0) := Prod.ext hu' hz
    rwa [hU] at hl
  have q : Tendsto (fun t : (S × G) × ℂ => (t.1.1,t.2)) (𝓝 ((p,g),0)) (𝓝 (p,0)) :=
    continuousAt_fst.fst.tendsto.prodMk_nhds continuousAt_snd.tendsto
  have q' : Tendsto (fun t : (S × G) × ℂ => (t.1,t.2,(0 : ℂ))) (𝓝 ((p,g),0))
      (𝓝 ((p,g),0)) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds tendsto_const_nhds)
  filter_upwards [q.eventually hx, q'.eventually (A.inverse g)] with t e e'
  exact e'.trans e

end SectionConjecture.LogBound.PlaneAnchor.Node
