import SectionConjecture.LogBound.CurveAnchor.Multiplier
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InductionTheorem
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Tensor
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Dual

/-!
# Projection for the plane Hom system

The growth and link tests use the same coefficient and the same order
of tensor factors. The projection witness is retained for later changes
of the base and of the free parameter chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix Filter
open scoped unitInterval Matrix.Norms.Elementwise
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {S : Hall} {n y : Type} [DecidableEq n] [Fintype n] [DecidableEq y] [Fintype y]

/-- The Hom from Legendre to the plane system. -/
def block {H : Hall} (D : Coeff H n) (L : Coeff H (Fin 2)) := D.tensor L.dual

variable (Y : Panel 2 S y) (b : CurveInduction S)
    (D : Coeff b.star.U.H n) (L : Coeff b.star.U.H (Fin 2))

/-- Growth along all approaches, with the logarithm allowed an asymptotic error. -/
def Mild : Prop :=
  ∀ (p : I → b.star.U.H.Mark), ContinuousOn p (Set.Ioi 0) →
    ∀ z : I → ℂ, ContinuousOn z (Set.Ioi 0) →
    ∀ x : b.Y.Pt,
    Tendsto (fun i => b.star.loc.pt (b.star.U.H.loc (p i))) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) →
    (x b.t = 0 → Tendsto (fun i => Puiseux.q (z i) /
      b.star.U.H.eval (p i) (b.star.loc.ψ b.t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) →
    ∃ k : ℕ,
      (fun i => ((block D L).P (p i)).val) =O[nhdsWithin 0 (Set.Ioi 0)] (fun i => (1 + ‖z i‖)^k) ∧
      (fun i => ((block D L).P (p i))⁻¹.val) =O[nhdsWithin 0 (Set.Ioi 0)] (fun i => (1 + ‖z i‖)^k)

variable [Tangent.Current]

/-- Compatibility with all choices of multiplier and all linked edges. -/
def Links : Prop :=
  ∀ (S' U : Hall) (e : Tangent.Edge S'.A U.A)
    (f : Pass U b.star.U.H) (g : Pass S' S) (a : b.Y.A →+* e.A),
    f.ψ.comp b.star.loc.ψ = e.loc.comp a →
    g.ψ = (e.base.comp a).comp b.x.ψ →
    ∀ d : e.A, IsUnit d → e.base d = 1 → e.t = a b.t * d →
    Nonempty (Link e ((block D L).pull f) (Hom.id S') (Y.pull g))

/-- Keep the projection itself so that its rich fibre can be used on a cover. -/
theorem atProjection [Nonempty n] (hd : D.Good) (hl : L.Good) (wt : D.w = L.w)
    (rich : Rich (block D L).toArithmeticSystem)
    (m : Mild b D L) (lk : Links Y b D L) :
    AtProjection Y b (block D L) := by
  refine ⟨inferInstance, hd.tensor hl.dual, ?_, rich, m, lk⟩
  change D.w + -L.w = 0
  rw [wt, add_neg_cancel]

end SectionConjecture.LogBound.PlaneAnchor
