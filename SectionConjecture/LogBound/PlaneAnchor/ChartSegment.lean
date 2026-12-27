import Mathlib.Analysis.Calculus.Deriv.Shift
import SectionConjecture.LogBound.PlaneAnchor.ChartIntegral
import SectionConjecture.LogBound.PlaneAnchor.Crossing

/-!
# Densities on subintervals of a marked path

An affine change of parameter gives the correct speed even at the switch
between the two plane charts. In the node chart the speed separates into
the logarithmic increment and the derivative of the parameter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

namespace PlaneTest

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Geo

private theorem segment_quotient {g : ℝ → ℂ} {a b t : ℝ} {u P C : ℂ}
    (hn : P ≠ 0) (hd : HasDerivAt (fun r => g (a + (b - a) * r)) (u * P * C) t) :
    (b - a) • (deriv g (a + (b - a) * t) / P) = u * C := by
  rw [← smul_div_assoc, ← deriv_comp_const_add g a ((b - a) * t),
    ← deriv_comp_mul_left (b - a) (fun r => g (a + r)), hd.deriv, mul_comm u P,
    mul_assoc, mul_div_cancel_left₀ _ hn]

/-- The two coordinate derivatives determine the density with the subdivision speed,
including on a piece where one of the plane coordinates is stationary. -/
theorem chartDensity_segment {Y : SchFT ℂ} {f : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))}
    {a b t : ℝ} (x y p q A : Γ(Y.X, ⊤)) (cop : IsCoprime p q) {u C : ℂ}
    (hx : HasDerivAt (fun r => (f (a + (b - a) * r)).val.evalΓ x)
      (u * (f (a + (b - a) * t)).val.evalΓ p * C) t)
    (hy : HasDerivAt (fun r => (f (a + (b - a) * r)).val.evalΓ y)
      (u * (f (a + (b - a) * t)).val.evalΓ q * C) t) :
    (b - a) • chartDensity f x y p q A (a + (b - a) * t) =
      u * ((f (a + (b - a) * t)).val.evalΓ A * C) := by
  classical
  rw [chartDensity, ← mul_smul_comm, mul_left_comm u]
  congr 1
  split
  next h =>
    have hq : (f (a + (b - a) * t)).val.evalΓ q ≠ 0 := by
      intro e
      obtain ⟨c, d, hcd⟩ := cop
      have eq := congrArg (f (a + (b - a) * t)).val.evalΓ hcd
      simp [e, h] at eq
    exact segment_quotient (g := fun r => (f r).val.evalΓ y) hq hy
  next h => exact segment_quotient (g := fun r => (f r).val.evalΓ x) h hx

end PlaneTest

namespace PlaneAnchor.Node

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {ρ : ℝ → ℝ} {t v : ℝ}

/-- Velocity of the crossing with an arbitrary differentiable time parameter. -/
theorem hasDerivAt_traverse (p : B) (a b L : ℂ) (hρ : HasDerivAt ρ v t) :
    let z := traverse a b L (ρ t)
    HasDerivAt (fun r => (p, traverse a b L (ρ r))) (v • L • (0, z.1, -z.2)) t := by
  have hu := (hρ.ofReal_comp.mul_const L).cexp.const_mul a
  have hv := (((hasDerivAt_const t (1 : ℂ)).sub hρ.ofReal_comp).mul_const L).cexp.const_mul b
  convert (hasDerivAt_const t p).prodMk (hu.prodMk hv) using 1
  · rfl
  simp only [traverse, Prod.smul_mk, smul_zero, smul_eq_mul, Complex.real_smul, Pi.sub_apply]
  congr 2 <;> ring

/-- Chain rule for a chart coordinate on a logarithmic crossing. -/
theorem hasDerivAt_comp_traverse (p : B) (a b L : ℂ) (hρ : HasDerivAt ρ v t)
    {x : B × ℂ × ℂ → ℂ} (hx : DifferentiableAt ℂ x (p, traverse a b L (ρ t))) :
    let z := traverse a b L (ρ t)
    HasDerivAt (fun r => x (p, traverse a b L (ρ r)))
      ((v : ℂ) * L * fderiv ℂ x (p, z) (0, z.1, -z.2)) t := by
  have d := (hx.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (hasDerivAt_traverse p a b L hρ)
  dsimp only
  rw [mul_assoc, ← smul_eq_mul L, ← map_smul, ← Complex.real_smul]
  rw [map_smul] at d
  exact d

end PlaneAnchor.Node

end SectionConjecture.LogBound
