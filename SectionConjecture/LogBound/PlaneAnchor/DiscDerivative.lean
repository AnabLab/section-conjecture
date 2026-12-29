import SectionConjecture.LogBound.PlaneAnchor.DiscDensity

/-!
# Reading a marked arc in a regular disc of the plane curve
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Arc.LocalDisc

open Filter Topology

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F A : B × ℂ × ℂ → ℂ} {p : B} {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ}

/-- The hypotheses for computing the velocity in the chosen linear coordinate. -/
structure Regular (D : LocalDisc F p z k) (t : B × ℂ) : Prop where
  disc : AnalyticAt ℂ D.xy t
  plane : AnalyticAt ℂ F (t.1, D.xy t)
  equation : ∀ᶠ s in 𝓝 t, k (D.xy s) = s.2 ∧ F (s.1, D.xy s) = 0
  nonzero : det k F (t.1, D.xy t) ≠ 0

/-- The disc stays regular in a neighbourhood of its centre. -/
theorem regular (D : LocalDisc F p z k) (hf : AnalyticAt ℂ F (p, z))
    (hn : det k F (p, z) ≠ 0) : ∀ᶠ t in 𝓝 (p, k z), D.Regular t := by
  have ht : Tendsto (fun t => (t.1, D.xy t)) (𝓝 (p, k z)) (𝓝 (p, z)) := by
    simpa only [D.centre] using (analyticAt_fst.prod D.analytic).continuousAt.tendsto
  filter_upwards [D.analytic.eventually_analyticAt, ht.eventually hf.eventually_analyticAt,
    D.equation.eventually_nhds, ht.eventually ((analyticAt_det k hf).continuousAt.eventually_ne hn)]
    with t hd hp he hne
  exact ⟨hd, hp, he, hne⟩

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Geo

/-- The rescaled density of the marked loop is the density in the projection
coordinate multiplied by the velocities of the arc and the change of speed. -/
theorem Regular.chartDensity_arc {D : LocalDisc F p z k} {s : B}
    {t v : ℝ} {ρ : ℝ → ℝ} {γ : ℝ → ℂ} {γ' : ℂ}
    {Y : SchFT ℂ} {g : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))} {a b : ℝ}
    (h : D.Regular (s, γ (ρ t))) (X Y' P Q N : Γ(Y.X, ⊤)) (cop : IsCoprime P Q)
    (hρ : HasDerivAt ρ v t) (hγ : HasDerivAt γ γ' (ρ t))
    (cx : ∀ᶠ r in 𝓝 t, (g (a + (b - a) * r)).val.evalΓ X = (D.xy (s, γ (ρ r))).1)
    (cy : ∀ᶠ r in 𝓝 t, (g (a + (b - a) * r)).val.evalΓ Y' = (D.xy (s, γ (ρ r))).2) :
    let u := (s, γ (ρ t))
    let pt := (g (a + (b - a) * t)).val
    pt.evalΓ P = fderiv ℂ F (s, D.xy u) (0, 0, 1) →
    pt.evalΓ Q = -fderiv ℂ F (s, D.xy u) (0, 1, 0) →
    pt.evalΓ N = A (s, D.xy u) →
    v • (D.density A u * γ') =
      (b - a) • PlaneTest.chartDensity g X Y' P Q N (a + (b - a) * t) := by
  intro u pt hP hQ hN
  have hd := h.disc.differentiableAt
  obtain ⟨dx, dy⟩ := disc_tangent hd h.plane.differentiableAt h.equation h.nonzero
  refine PlaneTest.chartDensity_arc (s := s)
    (x := fun r => (D.xy r).1) (y := fun r => (D.xy r).2)
    (A := fun r => A (r.1, D.xy r)) (C := fun r => (det k F (r.1, D.xy r))⁻¹)
    X Y' P Q N cop hρ hγ cx cy hd.fst hd.snd ?_ ?_ hN
  · rw [hP]
    exact dx
  · rw [hQ]
    exact dy

end SectionConjecture.LogBound.PlaneAnchor.Arc.LocalDisc
