import SectionConjecture.LogBound.PlaneAnchor.ChartSegment
import SectionConjecture.LogBound.PlaneAnchor.LocalIntegrals

/-!
# Reading one piece inside a longer path

A piece has a specified point in the fibre at each parameter, and a pair
of coordinate formulas extending beyond the endpoints. The differential
calculation only uses the coordinate germs and the point at the evaluation
time. In particular it is independent of all the other pieces of the path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open AlgebraicGeometry Filter Set Topology
open scoped unitInterval

variable {Y : SchFT ℂ}

/-- The scalar integrand in the time of the original arc, tested after
a differentiable change of parameter on a portion of the full loop. -/
def Reads (X Y' P Q D : Γ(Y.X, ⊤)) (q : I → Y.pt (Sp.pt (RingHom.id ℂ)))
    (z : ℝ → ℂ × ℂ) (F : ℝ → ℂ) : Prop :=
  ∀ (g : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))) (a b t v : ℝ) (ρ : ℝ → ℝ)
    (h : ρ t ∈ Icc (0 : ℝ) 1), HasDerivAt ρ v t →
    g (a + (b - a) * t) = q ⟨ρ t, h⟩ →
    (∀ᶠ s in 𝓝 t, (g (a + (b - a) * s)).val.evalΓ X = (z (ρ s)).1) →
    (∀ᶠ s in 𝓝 t, (g (a + (b - a) * s)).val.evalΓ Y' = (z (ρ s)).2) →
    v • F (ρ t) = (b - a) • PlaneTest.chartDensity g X Y' P Q D (a + (b - a) * t)

end SectionConjecture.LogBound.PlaneAnchor.Clock
