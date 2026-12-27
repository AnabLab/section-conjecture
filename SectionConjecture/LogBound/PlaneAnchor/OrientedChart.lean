import SectionConjecture.LogBound.PlaneAnchor.BranchAxis
import SectionConjecture.LogBound.PlaneAnchor.BranchDirection
import SectionConjecture.LogBound.PlaneAnchor.BranchParameter

/-!
# Ordering the chart to start the crossing on a specified branch

At a joining node choose the line as the first branch. This puts the
positive initial waist on the line. The branch parameter used in the
identification is independent of the higher perturbation coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ S]
  {p : S} {a : S → ℂ × ℂ} {F : Pencil S G} {b : S × ℂ → ℂ × ℂ}

/-- A single ordering works in the whole family. The inverse of the branch
parameter is the first coordinate of the forward chart at zero perturbation. -/
theorem Charts.orient (A : Charts F p a)
    (hb : AnalyticAt ℂ b (p, 0)) (h₀ : ∀ᶠ s in 𝓝 p, b (s,0) = a s)
    (hf : ∀ᶠ t in 𝓝 (p, (0 : ℂ)), F.central (t.1, b t) = 0)
    (hd : fderiv ℂ b (p,0) (0,1) ≠ 0) :
    ∃ (D : Charts F p a) (v : S × ℂ → ℂ), (D = A ∨ D = A.swap) ∧
      AnalyticAt ℂ v (p,0) ∧ (∀ᶠ s in 𝓝 p, v (s,0) = 0) ∧
      (∀ᶠ t in 𝓝 (p,(0 : ℂ)), v (t.1, ((D.chart 0).uv ((t.1,0,0), b t)).1) = t.2) ∧
      ∀ g : G, ∀ᶠ t in 𝓝 ((p,g),(0 : ℂ)),
        (D.chart g).xy ((t.1.1,t.1.2,0),t.2,0) = b (t.1.1, v (t.1.1,t.2)) := by
  obtain ⟨D, hD, hn⟩ := A.branch_direction hb h₀.self_of_nhds hd
  let f := fun t : S × ℂ => ((D.chart 0).uv ((t.1,0,0), b t)).1
  have ha : AnalyticAt ℂ f (p,0) :=
    analyticAt_fst.comp ((D.valid 0).forward.comp_of_eq
      ((analyticAt_fst.prod analyticAt_const).prod hb) (Prod.ext rfl h₀.self_of_nhds))
  have hz : ∀ᶠ s in 𝓝 p, f (s,0) = 0 := by
    filter_upwards [h₀, (D.valid 0).origins] with s hs he
    simp only [f, hs, he, Prod.fst_zero]
  obtain ⟨v, hv, hv₀, hl, hr⟩ := branch_parameter ha hz.self_of_nhds hn
  have vt : Tendsto (fun t => (t.1,v t)) (𝓝 (p,0)) (𝓝 (p,0)) := by
    simpa only [hv₀] using continuousAt_fst.tendsto.prodMk_nhds hv.continuousAt.tendsto
  have h : ∀ᶠ s in 𝓝 p, v (s,0) = 0 := by
    have ht : Tendsto (fun s : S => (s,(0 : ℂ))) (𝓝 p) (𝓝 (p,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hl, hz] with s hs he
    simpa only [he] using hs
  refine ⟨D, v, hD, hv, h, hl, ?_⟩
  apply D.on_axis (b := fun t => b (t.1,v t)) ?_ ?_ (vt.eventually hf) hr
  · unfold ContinuousAt; simpa only [hv₀] using
      (show Tendsto (fun t => b (t.1,v t)) (𝓝 (p,0)) (𝓝 (b (p,0))) from
        hb.continuousAt.tendsto.comp vt)
  · filter_upwards [h, h₀] with s hs he
    rw [hs, he]

end SectionConjecture.LogBound.PlaneAnchor.Node
