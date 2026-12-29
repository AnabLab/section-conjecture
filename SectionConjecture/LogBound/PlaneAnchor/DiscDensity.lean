import SectionConjecture.LogBound.PlaneAnchor.RegularDisc

/-!
# The affine density in a regular coordinate

If the first coordinate is a linear form k, the coefficient of the
plane differential is the numerator divided by the vertical determinant
of (k,F). This also works at ramification points of either standard
projection. Only the determinant for k has to be nonzero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Topology

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F A : B × ℂ × ℂ → ℂ} {p : B} {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ}

private lemma vertical {b : B} {v : ℂ × ℂ} (hF : DifferentiableAt ℂ F (b,v)) (d : ℂ × ℂ) :
    fderiv ℂ (fun w => F (b,w)) v d = fderiv ℂ F (b,v) (0,d) := by
  have h := hF.hasFDerivAt.comp v ((hasFDerivAt_const b v).prodMk (hasFDerivAt_id _))
  rw [show fderiv ℂ (fun w => F (b,w)) v = _ from h.fderiv]
  rfl

variable {B' : Type} [NormedAddCommGroup B'] [NormedSpace ℂ B']
  {F' A' : B' × ℂ × ℂ → ℂ} {p' : B'} {X : Type} [TopologicalSpace X] {x : X}
  {u : X → B} {u' : X → B'}

/-- Differentiation in the two plane coordinates preserves a germ of
agreement along the face, even for different ambient parameter spaces. -/
theorem det_face (k : ℂ × ℂ →L[ℂ] ℂ) (hF : AnalyticAt ℂ F (p,z)) (hF' : AnalyticAt ℂ F' (p',z))
    (hu : Tendsto u (𝓝 x) (𝓝 p)) (hu' : Tendsto u' (𝓝 x) (𝓝 p'))
    (he : ∀ᶠ t in 𝓝 (x,z), F (u t.1,t.2) = F' (u' t.1,t.2)) :
    ∀ᶠ t in 𝓝 (x,z), det k F (u t.1,t.2) = det k F' (u' t.1,t.2) := by
  have h : Tendsto (fun t : X × ℂ × ℂ => (u t.1,t.2)) (𝓝 (x,z)) (𝓝 (p,z)) :=
    (hu.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  have h' : Tendsto (fun t : X × ℂ × ℂ => (u' t.1,t.2)) (𝓝 (x,z)) (𝓝 (p',z)) :=
    (hu'.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  filter_upwards [he.eventually_nhds, h.eventually hF.eventually_analyticAt,
    h'.eventually hF'.eventually_analyticAt] with t ht hf hf'
  have e : (fun v => F (u t.1,v)) =ᶠ[𝓝 t.2] fun v => F' (u' t.1,v) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ht
  have eq (d : ℂ × ℂ) : fderiv ℂ F (u t.1,t.2) (0,d) = fderiv ℂ F' (u' t.1,t.2) (0,d) :=
    (vertical hf.differentiableAt d).symm.trans
      ((congrArg (· d) (e.fderiv_eq (𝕜 := ℂ))).trans (vertical hf'.differentiableAt d))
  rw [det, det, eq, eq]

namespace LocalDisc

variable (D : LocalDisc F p z k)

/-- The coefficient in the fixed projection coordinate. -/
def density (A : B × ℂ × ℂ → ℂ) (t : B × ℂ) : ℂ :=
  A (t.1,D.xy t) * (det k F (t.1,D.xy t))⁻¹

theorem analyticAt_density (hF : AnalyticAt ℂ F (p,z)) (hd : det k F (p,z) ≠ 0)
    (hA : AnalyticAt ℂ A (p,z)) : AnalyticAt ℂ (D.density A) (p,k z) := by
  exact (hA.mul ((analyticAt_det k hF).inv hd)).comp_of_eq
    (analyticAt_fst.prod D.analytic) (Prod.ext rfl D.centre)

/-- The density of the disc depends on the restrictions of the plane equation
and the numerator to the face. -/
theorem density_face (D' : LocalDisc F' p' z k)
    (hF : AnalyticAt ℂ F (p,z)) (hF' : AnalyticAt ℂ F' (p',z))
    (hu : Tendsto u (𝓝 x) (𝓝 p)) (hu' : Tendsto u' (𝓝 x) (𝓝 p'))
    (he : ∀ᶠ t in 𝓝 (x,z), F (u t.1,t.2) = F' (u' t.1,t.2))
    (ha : ∀ᶠ t in 𝓝 (x,z), A (u t.1,t.2) = A' (u' t.1,t.2)) :
    ∀ᶠ t in 𝓝 (x,k z), D.density A (u t.1,t.2) = D'.density A' (u' t.1,t.2) := by
  have h : Tendsto (fun t : X × ℂ => (u t.1,t.2)) (𝓝 (x,k z)) (𝓝 (p,k z)) :=
    (hu.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  have ht : Tendsto (fun t : X × ℂ => D.xy (u t.1,t.2)) (𝓝 (x,k z)) (𝓝 z) := by
    simpa only [Function.comp_def, D.centre] using D.analytic.continuousAt.tendsto.comp h
  have hi := continuousAt_fst.tendsto.prodMk_nhds ht
  filter_upwards [D.face D' hu hu' he, hi.eventually ha,
    hi.eventually (det_face k hF hF' hu hu' he)] with t e h₁ h₂
  simp only [density, ← e]
  exact congrArg₂ (· * ·) h₁ (congrArg Inv.inv h₂)

end LocalDisc

end SectionConjecture.LogBound.PlaneAnchor.Arc
