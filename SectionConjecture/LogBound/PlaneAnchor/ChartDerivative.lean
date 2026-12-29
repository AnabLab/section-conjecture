import SectionConjecture.LogBound.PlaneAnchor.ChartCrossing
import SectionConjecture.LogBound.PlaneAnchor.ChartDensity
import SectionConjecture.LogBound.PlaneAnchor.PencilCentre

/-!
# Crossing densities in a nodal chart

The derivative identities use the normal form on a neighbourhood of each
point of a crossing. One closed box works for every nearby parameter and
for every choice of numerator.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Filter Metric Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {C : Chart S G} {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {g : G}

/-- The differentiability and equation germs for reading a crossing at one point. -/
structure CrossingAt (C : Chart S G) (F : Pencil S G)
    (y : S × G × ℂ) (z : ℂ × ℂ) : Prop where
  inverse : DifferentiableAt ℂ C.xy (y, z)
  plane : DifferentiableAt ℂ F.equation (y, C.xy (y, z))
  equation : ∀ᶠ t in 𝓝 (y, z), F.equation (t.1, C.xy t) =
    1 * (t.2.1 * t.2.2 - t.1.2.2 * C.h t.1)

/-- The crossing hypotheses hold throughout a neighbourhood of the centre. -/
theorem At.crossingAt (hc : C.At F p a g) (hf : F.Nodal p a) :
    ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ)), C.CrossingAt F t.1 t.2 := by
  have he : C.xy ((p, g, 0), 0) = a p := hc.face.self_of_nhds.1
  have ht : Tendsto (fun t => (t.1, C.xy t))
      (𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ))) (𝓝 ((p, g, 0), a p)) := by
    rw [← he]
    exact continuousAt_fst.tendsto.prodMk_nhds hc.inverse.continuousAt.tendsto
  filter_upwards [hc.inverse.eventually_analyticAt,
    ht.eventually (hf.analytic g).eventually_analyticAt,
    hc.traverse_equation.eventually_nhds] with t hi hp hq
  exact ⟨hi.differentiableAt, hp.differentiableAt, hq⟩

/-- One radius works for all crossings in the closed box over nearby parameters. -/
theorem At.crossing_radius (hc : C.At F p a g) (hf : F.Nodal p a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z : ℂ × ℂ, ‖z‖ ≤ r → C.CrossingAt F y z := by
  obtain ⟨U, hU, W, hW, hw⟩ := mem_nhds_prod_iff.mp (hc.crossingAt hf)
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp hW
  refine ⟨r, hr, ?_⟩
  filter_upwards [hU] with y hy z hz
  exact hw (a := (y, z)) ⟨hy, hs (mem_closedBall_zero_iff.mpr hz)⟩

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Geo

variable {Y : SchFT ℂ} {γ : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))}
  {l r t v : ℝ} {ρ : ℝ → ℝ} {u₀ v₀ L : ℂ} {y : S × G × ℂ}

/-- The actual chart density along a crossing or a waist, including the change of speed. -/
theorem CrossingAt.chartDensity_traverse
    (hc : C.CrossingAt F y (traverse u₀ v₀ L (ρ t)))
    (B : (S × G × ℂ) × ℂ × ℂ → ℂ) (X Y' P Q D : Γ(Y.X, ⊤)) (cop : IsCoprime P Q)
    (hρ : HasDerivAt ρ v t)
    (cx : ∀ᶠ s in 𝓝 t, (γ (l + (r - l) * s)).val.evalΓ X =
      (C.xy (y, traverse u₀ v₀ L (ρ s))).1)
    (cy : ∀ᶠ s in 𝓝 t, (γ (l + (r - l) * s)).val.evalΓ Y' =
      (C.xy (y, traverse u₀ v₀ L (ρ s))).2) :
    let z := traverse u₀ v₀ L (ρ t)
    let pt := (γ (l + (r - l) * t)).val
    z.1 * z.2 = y.2.2 * C.h y →
    pt.evalΓ P = fderiv ℂ F.equation (y, C.xy (y, z)) (0, 0, 1) →
    pt.evalΓ Q = -fderiv ℂ F.equation (y, C.xy (y, z)) (0, 1, 0) →
    pt.evalΓ D = B (y, C.xy (y, z)) →
    v • (L * C.density B (y, z)) =
      (r - l) • PlaneTest.chartDensity γ X Y' P Q D (l + (r - l) * t) := by
  intro z pt hz hp hq hd
  exact PlaneTest.chartDensity_traverse (g := γ) (a := l) (b := r) (s := y)
    (u₀ := u₀) (v₀ := v₀) (L := L)
    (x := fun t => (C.xy t).1) (y := fun t => (C.xy t).2)
    (A := fun t => B (t.1, C.xy t)) (F := F.equation)
    (h := fun _ => 1) (w := fun s => s.2.2 * C.h s)
    X Y' P Q D cop hρ cx cy hc.inverse.fst hc.inverse.snd (differentiableAt_const 1)
    hc.plane hc.equation hz one_ne_zero hp hq hd

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
