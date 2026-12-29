import SectionConjecture.LogBound.PlaneAnchor.ArcEndpoints
import SectionConjecture.LogBound.PlaneAnchor.CylinderLabels
import SectionConjecture.LogBound.PlaneAnchor.SeamSections

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {a : S → ℂ × ℂ}

/-- Interchanging the two plane coordinates fixes the points with zero plane coordinates. -/
private theorem eventually_swap {X : Type} [TopologicalSpace X] {x : X}
    {P : X × ℂ × ℂ → Prop} (hP : ∀ᶠ t in nhds (x, (0 : ℂ × ℂ)), P t) :
    ∀ᶠ t in nhds (x, (0 : ℂ × ℂ)), P (t.1, t.2.2, t.2.1) :=
  ((show Continuous fun t : X × ℂ × ℂ => (t.1, t.2.2, t.2.1) by fun_prop).tendsto
    (x, 0)).eventually hP

/-- Seam sections over two charts give endpoint pairs at all small nonzero cuts. -/
private theorem seam_endpoints (g : G) (xy : G → (S × G × ℂ) × ℂ × ℂ → ℂ × ℂ)
    (h : G → S × G × ℂ → ℂ) (ha : ∀ k, AnalyticAt ℂ (xy k) ((p, k, 0), 0))
    (hh : ∀ k, AnalyticAt ℂ (h k) (p, k, 0))
    (he : ∀ k, ∀ᶠ t in nhds ((p, k, (0 : ℂ)), (0 : ℂ × ℂ)),
      F.equation (t.1, xy k t) = t.2.1 * t.2.2 - t.1.2.2 * h k t.1)
    (hi : ∀ᶠ t in nhds ((p, g), (0 : ℂ × ℂ)),
      xy g ((t.1.1, t.1.2, 0), t.2) = xy 0 ((t.1.1, 0, 0), t.2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : ℂ, c ≠ 0 → ‖c‖ < r → ∃ e : Arc.Endpoint F p g,
      e.moving = (fun y => seamPoint (xy g) (h g) (y, c)) ∧
        e.reference = (fun y => seamPoint (xy 0) (h 0) (y, c)) := by
  obtain ⟨r, hr, hs, hf⟩ := seam_sections p g F.equation xy h ha hh he hi
  refine ⟨r, hr, fun c hc hcr => ?_⟩
  have key (k : G) (hk : k = g ∨ k = 0) : ∀ᶠ y in nhds (p, k, (0 : ℂ)),
      AnalyticAt ℂ (seamPoint (xy k) (h k)) (y, c) ∧
        F.equation (y, seamPoint (xy k) (h k) (y, c)) = 0 :=
    (hs k hk ‖c‖ (norm_pos_iff.mpr hc)).mono fun y hy => hy c le_rfl hcr.le
  have an (k : G) (hk : k = g ∨ k = 0) :
      AnalyticAt ℂ (fun y => seamPoint (xy k) (h k) (y, c)) (p, k, 0) :=
    (key k hk).self_of_nhds.1.fun_comp_of_eq (by fun_prop) rfl
  exact ⟨⟨_, _, an g (.inl rfl), an 0 (.inr rfl), (key g (.inl rfl)).mono fun y hy => hy.2,
    (key 0 (.inr rfl)).mono fun y hy => hy.2, hf.mono fun s hs => hs c hcr.le⟩, rfl, rfl⟩

/-- Over a matched pair of charts the ends at phase one are analytic
sections for both pencils, with the same restriction to time zero. -/
theorem Charts.rim_endpoints (C : Charts F p a) (g : G) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : ℂ, c ≠ 0 → ‖c‖ < r →
      ∃ lo hi : Arc.Endpoint F p g,
        lo.moving = (fun y => (C.chart g).lower y c 1) ∧
        lo.reference = (fun y => (C.chart 0).lower y c 1) ∧
        hi.moving = (fun y => (C.chart g).upper y c 1) ∧
        hi.reference = (fun y => (C.chart 0).upper y c 1) := by
  obtain ⟨r₁, hr₁, hlo⟩ := seam_endpoints (F := F) g (fun k => (C.chart k).xy)
    (fun k => (C.chart k).h) (fun k => (C.valid k).inverse) (fun k => (C.valid k).unit)
    (fun k => (C.valid k).equation) (C.inverse g)
  obtain ⟨r₂, hr₂, hhi⟩ := seam_endpoints (F := F) g
    (fun k t => (C.chart k).xy (t.1, t.2.2, t.2.1)) (fun k => (C.chart k).h)
    (fun k => (C.valid k).inverse.fun_comp_of_eq (analyticAt_fst.prod
      ((analyticAt_snd.fun_comp_of_eq analyticAt_snd rfl).prod
        (analyticAt_fst.fun_comp_of_eq analyticAt_snd rfl))) rfl)
    (fun k => (C.valid k).unit)
    (fun k => (eventually_swap (C.valid k).equation).mono fun t ht => ht.trans (by ring))
    (eventually_swap (C.inverse g))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun c hc hcr => ?_⟩
  obtain ⟨lo, h₁, h₂⟩ := hlo c hc (hcr.trans_le (min_le_left _ _))
  obtain ⟨hi, h₃, h₄⟩ := hhi c hc (hcr.trans_le (min_le_right _ _))
  refine ⟨lo, hi, h₁.trans ?_, h₂.trans ?_, h₃.trans ?_, h₄.trans ?_⟩ <;> funext y <;>
    simp only [seamPoint, Chart.lower, Chart.upper, inv_one, Circle.coe_one, mul_one]

end SectionConjecture.LogBound.PlaneAnchor.Node
