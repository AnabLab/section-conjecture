import SectionConjecture.Ported.OAI.PlotDifferential
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Analytic Geo LogFam
open PlotDifferential

/-- Evaluate the original affine generator in the variable x + s y, even at a
zero of p, whenever the partial at fixed projected coordinate is nonzero. -/
theorem shear_density {Y : SchFT ℂ} {f : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))} {t : ℝ}
    (hf : SmoothAt f t) (x y p q A : Γ(Y.X, ⊤))
    (w : (rd (Sp.adj Y.π)).cdga.Piece 1)
    (hx : (rd (Sp.adj Y.π)).dx₁ x = p • w)
    (hy : (rd (Sp.adj Y.π)).dx₁ y = q • w)
    (s v : ℂ)
    (dx : DifferentiableAt ℝ (fun u => (f u).val.evalΓ x) t)
    (dy : DifferentiableAt ℝ (fun u => (f u).val.evalΓ y) t)
    (speed : HasDerivAt (fun u => (f u).val.evalΓ x + s * (f u).val.evalΓ y) v t)
    (reg : (f t).val.evalΓ p + s * (f t).val.evalΓ q ≠ 0) :
    density f t (A • w) = (f t).val.evalΓ A * v /
      ((f t).val.evalΓ p + s * (f t).val.evalΓ q) := by
  have ex : deriv (fun u => (f u).val.evalΓ x) t = (f t).val.evalΓ p * density f t w := by
    rw [← density_diff hf, hx, density_smul hf]
  have ey : deriv (fun u => (f u).val.evalΓ y) t = (f t).val.evalΓ q * density f t w := by
    rw [← density_diff hf, hy, density_smul hf]
  have hv : v = ((f t).val.evalΓ p + s * (f t).val.evalΓ q) * density f t w := by
    rw [speed.unique (dx.hasDerivAt.add (dy.hasDerivAt.const_mul s)), ex, ey]
    ring
  rw [density_smul hf, hv, mul_div_assoc, mul_div_cancel_left₀ _ reg]

end SectionConjecture.LogBound.PlaneTest
