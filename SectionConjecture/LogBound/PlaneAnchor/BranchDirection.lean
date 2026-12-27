import SectionConjecture.LogBound.PlaneAnchor.SwapChart

/-!
# Ordering the axes by a branch tangent
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ}

/-- A branch with nonzero vertical tangent has nonzero first coordinate derivative
after a possible exchange of the two axes throughout the family. -/
theorem Charts.branch_direction (A : Charts F p a) {b : S × ℂ → ℂ × ℂ}
    (hb : AnalyticAt ℂ b (p, 0)) (h0 : b (p, 0) = a p)
    (hne : fderiv ℂ b (p, 0) (0, 1) ≠ 0) :
    ∃ D : Charts F p a, (D = A ∨ D = A.swap) ∧
      fderiv ℂ (fun t : S × ℂ => ((D.chart 0).uv ((t.1, 0, 0), b t)).1)
        (p, 0) (0, 1) ≠ 0 := by
  let C := A.chart 0
  have d : C.At F p a 0 := A.valid 0
  let r : (S × ℂ) →L[ℂ] (S × G × ℂ) := (ContinuousLinearMap.fst ℂ S ℂ).prod 0
  let z : S × ℂ → ℂ × ℂ := fun t => C.uv (r t, b t)
  have ht := (r.analyticAt (p, 0)).prod hb
  have hm : (r (p, 0), b (p, 0)) = ((p, 0, 0), a p) := Prod.ext rfl h0
  have haz : AnalyticAt ℂ z (p, 0) := d.forward.comp_of_eq ht hm
  have hz : z (p, 0) = 0 := by
    have hcent : C.xy ((p, 0, 0), 0) = a p := d.face.self_of_nhds.1
    unfold z
    rw [hm, ← hcent]
    exact d.right.self_of_nhds
  have hs : Tendsto (fun t => (r t, b t)) (𝓝 (p, 0)) (𝓝 (r (p, 0), b (p, 0))) :=
    ht.continuousAt.tendsto
  rw [hm] at hs
  have he : (C.xy ∘ fun t => (r t, z t)) =ᶠ[𝓝 (p, 0)] b := hs.eventually d.left
  have hx : DifferentiableAt ℂ C.xy (r (p, 0), z (p, 0)) := by
    rw [hz]
    exact d.inverse.differentiableAt
  have dz := haz.differentiableAt.hasFDerivAt
  have den := hx.hasFDerivAt.comp (f := fun t => (r t, z t)) (p, 0)
    (r.hasFDerivAt.prodMk dz)
  have hn : fderiv ℂ z (p, 0) (0, 1) ≠ 0 := by
    intro e
    apply hne
    have hzero : (r.prod (fderiv ℂ z (p, 0))) (0, 1) = 0 := Prod.ext rfl e
    rw [(den.congr_of_eventuallyEq he.symm).fderiv, ContinuousLinearMap.comp_apply,
      hzero, map_zero]
  by_cases hu : (fderiv ℂ z (p, 0) (0, 1)).1 = 0
  · refine ⟨A.swap, Or.inr rfl, ?_⟩
    change fderiv ℂ (fun t => (z t).2) (p, 0) (0, 1) ≠ 0
    rw [dz.snd.fderiv]
    intro hv
    exact hn (Prod.ext hu hv)
  · refine ⟨A, Or.inl rfl, ?_⟩
    change fderiv ℂ (fun t => (z t).1) (p, 0) (0, 1) ≠ 0
    rw [dz.fst.fderiv]
    exact hu

end SectionConjecture.LogBound.PlaneAnchor.Node
