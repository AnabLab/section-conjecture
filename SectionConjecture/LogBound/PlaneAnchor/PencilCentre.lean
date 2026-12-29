import SectionConjecture.LogBound.PlaneAnchor.CriticalSection
import SectionConjecture.LogBound.PlaneAnchor.Quadratic
import SectionConjecture.LogBound.PlaneAnchor.NodeHessian

/-!
# Moving the critical point to the origin in a plane pencil

The critical point is locally unique. On the face every slice therefore
uses the same translation by the labelled node, independently of the free
coefficients. The Hessian determines the coefficients of the quadratic
expansion at the centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {g : G}

namespace Pencil

/-- The moving critical point in a neighbourhood of a fixed direction. -/
structure Centre (F : Pencil S G) (p : S) (a : S → ℂ × ℂ) (g : G) where
  c : S × G × ℂ → ℂ × ℂ
  analytic : AnalyticAt ℂ c (p, g, 0)
  critical : ∀ᶠ s in 𝓝 (p, g, (0 : ℂ)), fderiv ℂ (fun t => F.equation (s, t)) (c s) = 0
  face : ∀ᶠ t in 𝓝 (p, g), c (t.1, t.2, 0) = a t.1

omit [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G] in
/-- At time zero the entire equation is the original central equation. -/
theorem equation_face (F : Pencil S G) (s : S) (g : G) (z : ℂ × ℂ) :
    F.equation ((s, g, 0), z) = F.central (s, z) := by
  simp [equation]

/-- Joint analyticity near the marked node for any fixed direction. -/
theorem Nodal.analytic (D : F.Nodal p a) (g : G) :
    AnalyticAt ℂ F.equation ((p, g, 0), a p) := by
  let t := ((p, g, (0 : ℂ)), a p)
  have hw : AnalyticAt ℂ (fun z => z.1.2.2) t :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hr : AnalyticAt ℂ (fun z => (z.1.1, z.2)) t :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  exact ((D.central.comp_of_eq hr rfl).add (hw.mul (D.first.comp_of_eq hr rfl))).add ((hw.pow 2).mul (D.free g))

/-- Uniqueness forces the critical point to be the labelled node everywhere on the face. -/
theorem Nodal.centre_at [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    (D : F.Nodal p a) (g : G) : Nonempty (F.Centre p a g) := by
  have crit : fderiv ℂ (fun z => F.equation ((p, g, 0), z)) (a p) = 0 := by
    simp only [equation_face]
    exact D.node.self_of_nhds.2
  have tr : ordinary (fun t => F.equation ((p, g, 0), a p + t)) := by
    simp only [equation_face]
    exact D.transverse
  obtain ⟨c, h, _, hc, hu⟩ := critical_section (D.analytic g) crit tr
  have hs : ContinuousAt (fun q : S × G => ((q.1, q.2, (0 : ℂ)), a q.1)) (p,g) :=
    (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)).prodMk
      (D.centre.continuousAt.comp continuousAt_fst)
  refine ⟨c, h, hc, ?_⟩
  filter_upwards [hs.tendsto.eventually hu, (continuous_fst.tendsto (p,g)).eventually D.node]
    with q hq hq'
  apply hq
  simpa only [equation_face] using hq'.2

namespace Centre

variable (C : F.Centre p a g)

/-- The plane polynomial translated by the moving critical point. -/
def translate (z : (S × G × ℂ) × ℂ × ℂ) : ℂ :=
  F.equation (z.1, C.c z.1 + z.2)

/-- The translated equation does not depend on the free coefficients at time zero. -/
theorem translate_face :
    ∀ᶠ t in 𝓝 (p, g), ∀ z, C.translate ((t.1, t.2, 0), z) = F.central (t.1, a t.1 + z) := by
  filter_upwards [C.face] with t ht z
  simp only [translate, ht, equation_face]

/-- The critical germ at the chosen point. -/
theorem translate_analytic (D : F.Nodal p a) :
    AnalyticAt ℂ C.translate ((p, g, 0), 0) := by
  have ha : AnalyticAt ℂ
      (fun z : (S × G × ℂ) × ℂ × ℂ => (z.1, C.c z.1 + z.2)) ((p, g, 0), 0) :=
    analyticAt_fst.prod ((C.analytic.comp (f := Prod.fst) (x := ((p, g, 0), (0 : ℂ × ℂ)))
      analyticAt_fst).add analyticAt_snd)
  have e : C.c (p, g, 0) = a p := C.face.self_of_nhds
  exact (D.analytic g).comp_of_eq ha (by simp [e])

/-- The differential vanishes in the two vertical directions along the new origin. -/
theorem translate_critical (D : F.Nodal p a) :
    ∀ᶠ s in 𝓝 (p, g, (0 : ℂ)), ∀ v : ℂ × ℂ, fderiv ℂ C.translate (s, 0) (0, v) = 0 := by
  have hc : ContinuousAt (fun s => (s, (0 : ℂ × ℂ))) (p, g, (0 : ℂ)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc.tendsto.eventually (C.translate_analytic D).eventually_analyticAt, C.critical]
    with s hs hz v
  have ht := hs.differentiableAt.hasFDerivAt.comp (0 : ℂ × ℂ)
    (hasFDerivAt_prodMk_right s 0)
  have e : fderiv ℂ (fun z => C.translate (s, z)) 0 = 0 := by
    change fderiv ℂ (fun z => F.equation (s, C.c s + z)) 0 = 0
    rw [fderiv_comp_add_left (f := fun z => F.equation (s, z)), add_zero, hz]

  exact DFunLike.congr_fun (ht.fderiv.symm.trans e) v

end Centre
end Pencil
end SectionConjecture.LogBound.PlaneAnchor.Node
