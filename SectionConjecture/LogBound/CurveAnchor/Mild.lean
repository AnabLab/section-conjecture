import SectionConjecture.LogBound.CurveAnchor.Approach
import SectionConjecture.LogBound.CurveAnchor.ScaledRay

/-!
# Growth and the projection test for the Kummer anchor

Use a single marking of the cusp sector to control the two Legendre
factors. The period matrix of their Hom and its inverse each have
growth of order at most two on arbitrary paths of approach.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreTest

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients LegendreFamily Tangent
open FlagGeneration.CurveDetection LegendreBlock CurveAnchor
open Filter
open scoped unitInterval Topology Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}
    {y : S.Aˣ} {c : S.E} {f₁ f₂ : Pass b.star.U.H (line S.E).H}

/-- The exponent is independent of the approach, the limit point,
the marking changes and the winding of the supplied logarithm. -/
theorem mild (m : Model S.E) (hc : c ≠ 0) (maps : Maps y c b f₁ f₂)
    (p : I → b.star.U.H.Mark) (hp : ContinuousOn p (Set.Ioi 0))
    (z : I → ℂ) (hz : ContinuousOn z (Set.Ioi 0)) (x : b.Y.Pt)
    (lim : Tendsto (fun i => b.star.loc.pt (b.star.U.H.loc (p i))) (𝓝[>] 0) (𝓝 x))
    (rat : x b.t = 0 → Tendsto (fun i => Puiseux.q (z i) /
      b.star.U.H.eval (p i) (b.star.loc.ψ b.t)) (𝓝[>] 0) (𝓝 1)) :
    (fun i => ((hom m.L f₁ f₂).P (p i)).val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^2) ∧
    (fun i => ((hom m.L f₁ f₂).P (p i))⁻¹.val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^2) := by
  by_cases hx : x b.t = 0
  case neg => exact interior p z (hom_good _ _ _ m.ok) hp lim hx
  obtain ⟨hq,h₁,h₂⟩ := ratios p z maps lim hx (rat hx)
  have h := high_of_q hq
  obtain ⟨F⟩ := Legendre.frame m.leg
  have nz : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have ny := ((y.isUnit.map b.x.ψ).map x.toRingHom).ne_zero
  obtain ⟨a,a'⟩ := along F (f₁.lift ∘ p) (f₁.lift.continuous.comp_continuousOn hp)
    z hz h nz h₁
  obtain ⟨d,d'⟩ := along F (f₂.lift ∘ p) (f₂.lift.continuous.comp_continuousOn hp)
    z hz h (mul_ne_zero nz ny) h₂
  simp only [hom, Coeff.tensor_P, Coeff.dual_P, Coeff.pull_P, m.period]
  exact ⟨hom_bound h d a', hom_bound h d' a⟩

variable [Current] {n : Type} [Fintype n] [DecidableEq n]

/-- The remaining condition is the link over the supplied edge.
Use the same model and the two passes throughout. -/
theorem projection (V : Panel 2 S n) (m : Model S.E) (hc : c ≠ 0)
    (maps : Maps y c b f₁ f₂) (hr : Rich (hom m.L f₁ f₂).toArithmeticSystem)
    (link : ∀ (S' U : Hall) (e : Edge S'.A U.A)
      (f : Pass U b.star.U.H) (g : Pass S' S) (a : b.Y.A →+* e.A),
      f.ψ.comp b.star.loc.ψ = e.loc.comp a →
      g.ψ = (e.base.comp a).comp b.x.ψ →
      ∀ d : e.A, IsUnit d → e.base d = 1 → e.t = a b.t * d →
        Nonempty (Link e ((hom m.L f₁ f₂).pull f) (Hom.id S') (V.pull g))) :
    AtProjection V b (hom m.L f₁ f₂) where
  inhabited := inferInstance
  good := hom_good _ _ _ m.ok
  wt := hom_weight ..
  rich := hr
  mild p hp z hz x lim rat := ⟨2,mild m hc maps p hp z hz x lim rat⟩
  link := link

end SectionConjecture.LogBound.LegendreTest
