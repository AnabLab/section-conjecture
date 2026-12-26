import SectionConjecture.LogBound.PlaneAnchor.ChartSegment
import SectionConjecture.LogBound.PlaneAnchor.NodeDensity

/-!
# Reading the actual plane differential on a crossing

On the interior of a piece of the marked loop, suppose that the two
affine coordinates describe the given logarithmic interpolation in
a nodal chart. The factored plane equation determines the two derivatives.
The resulting density identity includes the chosen change of speed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Geo
open PlaneAnchor.Node

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Y : SchFT ℂ} {g : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))}
    {a b t v : ℝ} {ρ : ℝ → ℝ}
    {u₀ v₀ L : ℂ} {s : B} {x y A h F : B × ℂ × ℂ → ℂ} {w : B → ℂ}

/-- The time-scaled density on a marked crossing. This also applies to a waist. -/
theorem chartDensity_traverse (X Y' p q D : Γ(Y.X, ⊤)) (cop : IsCoprime p q)
    (hρ : HasDerivAt ρ v t)
    (cx : ∀ᶠ r in 𝓝 t, (g (a + (b - a) * r)).val.evalΓ X = x (s, traverse u₀ v₀ L (ρ r)))
    (cy : ∀ᶠ r in 𝓝 t, (g (a + (b - a) * r)).val.evalΓ Y' = y (s, traverse u₀ v₀ L (ρ r))) :
    let z := (s, traverse u₀ v₀ L (ρ t))
    let pt := (g (a + (b - a) * t)).val
    DifferentiableAt ℂ x z → DifferentiableAt ℂ y z →
    DifferentiableAt ℂ h z → DifferentiableAt ℂ F (s, x z, y z) →
    (∀ᶠ r in 𝓝 z, F (r.1, x r, y r) = h r * (r.2.1 * r.2.2 - w r.1)) →
    z.2.1 * z.2.2 = w s → h z ≠ 0 →
    pt.evalΓ p = fderiv ℂ F (s, x z, y z) (0, 0, 1) →
    pt.evalΓ q = -fderiv ℂ F (s, x z, y z) (0, 1, 0) → pt.evalΓ D = A z →
    v • (L * density A x y h z) =
      (b - a) • chartDensity g X Y' p q D (a + (b - a) * t) := by
  intro z pt hx hy hh hF eq hz hn hp hq hD
  obtain ⟨dx, dy⟩ := vertical_tangent hx hy hh hF eq hz hp hq hn
  have tx := hasDerivAt_comp_traverse s u₀ v₀ L hρ hx
  have ty := hasDerivAt_comp_traverse s u₀ v₀ L hρ hy
  have ex : HasDerivAt (fun r => (g (a + (b - a) * r)).val.evalΓ X)
      ((v : ℂ) * L * pt.evalΓ p * (jacobian x y z / h z)) t := by
    rw [mul_assoc _ (pt.evalΓ p), ← mul_div_assoc, ← dx]
    exact tx.congr_of_eventuallyEq cx
  have ey : HasDerivAt (fun r => (g (a + (b - a) * r)).val.evalΓ Y')
      ((v : ℂ) * L * pt.evalΓ q * (jacobian x y z / h z)) t := by
    rw [mul_assoc _ (pt.evalΓ q), ← mul_div_assoc, ← dy]
    exact ty.congr_of_eventuallyEq cy
  rw [chartDensity_segment X Y' p q D cop ex ey, Complex.real_smul, density, mul_assoc, mul_div_assoc]
  rw [show (g (a + (b - a) * t)).val.evalΓ D = A z from hD]

end SectionConjecture.LogBound.PlaneTest
