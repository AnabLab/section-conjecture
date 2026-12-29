import SectionConjecture.LogBound.PlaneAnchor.NodeChart
import SectionConjecture.LogBound.PlaneAnchor.DivideTime
import SectionConjecture.LogBound.PlaneAnchor.Smoothing

/-!
# The smoothing unit of the pencil at a moving centre

The value of the equation on a section through the nodes is divisible
by time. On each nearby time line its first jet is independent of both
the motion of the centre and the free coefficients of the pencil.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The value at the moving centre is minus time times a holomorphic germ.
The value of that germ on the face is fixed by the original pencil. -/
theorem Pencil.Nodal.unit_at [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} (D : F.Nodal p a) {g : G}
    {c : S × G × ℂ → ℂ × ℂ}
    (hk : AnalyticAt ℂ (fun t => F.equation (t, c t)) (p, g, 0))
    (hc : AnalyticAt ℂ c (p, g, 0))
    (hz : ∀ᶠ t in 𝓝 (p, g), c (t.1, t.2, 0) = a t.1) :
    ∃ h : S × G × ℂ → ℂ, AnalyticAt ℂ h (p, g, 0) ∧
      (∀ᶠ t in 𝓝 (p, g, (0 : ℂ)), F.equation (t, c t) = -(t.2.2 * h t)) ∧
      ∀ᶠ t in 𝓝 (p, g), h (t.1, t.2, 0) = -F.first (t.1, a t.1) := by
  let e := ContinuousLinearEquiv.prodAssoc ℂ S G ℂ
  have hn := (continuous_fst.tendsto (p, g)).eventually D.node
  have hk' := hk.comp_of_eq (e.toContinuousLinearMap.analyticAt ((p, g), 0)) rfl
  obtain ⟨q, hq, eq, _⟩ := divide_time hk' (by
    filter_upwards [hz, hn] with t ht ht'
    change F.equation ((t.1, t.2, 0), c (t.1, t.2, 0)) = 0
    simp [Pencil.equation, ht, ht'.1])
  let h := q ∘ e.symm
  have hh : AnalyticAt ℂ h (p, g, 0) :=
    hq.comp_of_eq (e.symm.toContinuousLinearMap.analyticAt _) rfl
  have he : ∀ᶠ t in 𝓝 (p, g, (0 : ℂ)), F.equation (t, c t) = -(t.2.2 * h t) :=
    (e.symm.continuous.tendsto (p, g, 0)).eventually eq
  refine ⟨h, hh, he, ?_⟩
  have face : Tendsto (fun t : S × G => (t.1, t.2, (0 : ℂ))) (𝓝 (p, g)) (𝓝 (p, g, 0)) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto (p, g)
  have base := continuous_fst.tendsto (p, g)
  have node := D.centre.continuousAt.tendsto.comp base
  have centre := base.prodMk_nhds node
  filter_upwards [hz, hn, face.eventually hc.eventually_analyticAt,
    face.eventually hh.eventually_analyticAt, face.eventually he.eventually_nhds,
    centre.eventually D.central.eventually_analyticAt,
    centre.eventually D.first.eventually_analyticAt,
    (face.prodMk_nhds node).eventually (D.free g).eventually_analyticAt]
    with t ht hnode hct hht het h₀ h₁ h₂
  let l := fun w : ℂ => (t.1, t.2, w)
  let x := c ∘ l
  have hl : AnalyticAt ℂ l 0 := analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hx : AnalyticAt ℂ x 0 := hct.comp (f := l) hl
  have x₀ : x 0 = a t.1 := ht
  have hF : AnalyticAt ℂ (fun z => F.central (t.1, z)) (x 0) :=
    h₀.comp_of_eq (analyticAt_const.prod analyticAt_id) (Prod.ext rfl x₀)
  have hf : AnalyticAt ℂ (fun w => F.first (t.1, x w)) 0 :=
    h₁.comp_of_eq (analyticAt_const.prod hx) (Prod.ext rfl x₀)
  have hg : AnalyticAt ℂ (fun w => F.free (l w, x w)) 0 :=
    h₂.comp_of_eq (hl.prod hx) (Prod.ext rfl x₀)
  have jet := smoothing_first_jet hx.differentiableAt hF.differentiableAt
    (by rw [x₀]; exact hnode.2) hf.continuousAt hg.continuousAt
    (continuousAt_const (y := (1 : ℂ))) (hht.comp (f := l) hl).continuousAt one_ne_zero (by
      filter_upwards [hl.continuousAt.tendsto.eventually het] with w hw
      simpa only [one_mul, zero_sub] using! hw)
  simpa only [Function.comp_apply, div_one, x₀] using! jet

end SectionConjecture.LogBound.PlaneAnchor.Node
