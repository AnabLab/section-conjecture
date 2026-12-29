import Mathlib.Analysis.Calculus.FDeriv.Analytic
import SectionConjecture.LogBound.PlaneAnchor.ChartSegment

/-!
# Reading a marked arc in a smooth coordinate disc

Either nonvanishing partial gives the same coefficient in the disc
coordinate. The derivative of the arc and the speed of the marked
subdivision are kept separate in the density formula.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open Filter Topology

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {s : B} {x y A C : B × ℂ → ℂ} {t v : ℝ} {ρ : ℝ → ℝ} {γ : ℝ → ℂ} {γ' : ℂ}

namespace PlaneAnchor.Arc

variable {z : B × ℂ} {P : B × ℂ → ℂ}

/-- Holomorphy of the coefficient on either regular chart. -/
theorem analyticAt_coefficient (hA : AnalyticAt ℂ A z) (hx : AnalyticAt ℂ x z)
    (hP : AnalyticAt ℂ P z) (hn : P z ≠ 0) :
    AnalyticAt ℂ (fun r => A r * (fderiv ℂ x r (0, 1) / P r)) z :=
  hA.mul ((((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : B × ℂ)).analyticAt _).comp
    hx.fderiv).div hP hn)

private lemma slice_deriv (hx : DifferentiableAt ℂ x z) :
    HasDerivAt (fun u => x (z.1, u)) (fderiv ℂ x z (0, 1)) z.2 :=
  hx.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))

/-- Differentiate the plane equation along the disc. On either chart
the chosen ratio recovers both coordinate derivatives. -/
theorem vertical_tangent {F : B × ℂ × ℂ → ℂ} {p q c : ℂ}
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z)
    (hF : DifferentiableAt ℂ F (z.1, x z, y z))
    (he : ∀ᶠ u in 𝓝 z.2, F (z.1, x (z.1, u), y (z.1, u)) = 0)
    (hp : p = fderiv ℂ F (z.1, x z, y z) (0, 0, 1))
    (hq : q = -fderiv ℂ F (z.1, x z, y z) (0, 1, 0))
    (hc : (p ≠ 0 ∧ c = fderiv ℂ x z (0, 1) / p) ∨
          (q ≠ 0 ∧ c = fderiv ℂ y z (0, 1) / q)) :
    fderiv ℂ x z (0, 1) = p * c ∧ fderiv ℂ y z (0, 1) = q * c := by
  have d := hF.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk ((slice_deriv hx).prodMk (slice_deriv hy)))
  have e := d.unique ((hasDerivAt_const z.2 (0 : ℂ)).congr_of_eventuallyEq he)
  have add (a b : ℂ) : ((0, a, b) : B × ℂ × ℂ) =
      a • ((0, 1, 0) : B × ℂ × ℂ) + b • ((0, 0, 1) : B × ℂ × ℂ) := by
    simp [Prod.smul_mk]
  rw [add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← hp, ← neg_eq_iff_eq_neg.mpr hq] at e
  have rel : p * fderiv ℂ y z (0, 1) = q * fderiv ℂ x z (0, 1) := by
    linear_combination e
  rcases hc with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
  · rw [mul_div_cancel₀ _ hn, ← mul_div_assoc, ← rel, mul_div_cancel_left₀ _ hn]
    exact ⟨rfl, rfl⟩
  · rw [mul_div_cancel₀ _ hn, ← mul_div_assoc, rel, mul_div_cancel_left₀ _ hn]
    exact ⟨rfl, rfl⟩

/-- The chain rule for a disc arc with a further real change of speed. -/
lemma hasDerivAt_comp_arc (s : B) (hρ : HasDerivAt ρ v t)
    (hγ : HasDerivAt γ γ' (ρ t)) (hx : DifferentiableAt ℂ x (s, γ (ρ t))) :
    HasDerivAt (fun r => x (s, γ (ρ r)))
      ((v : ℂ) * γ' * fderiv ℂ x (s, γ (ρ t)) (0, 1)) t := by
  have d := (slice_deriv hx).comp t (hγ.scomp t hρ)
  rw [Complex.real_smul, mul_comm] at d
  exact d

end PlaneAnchor.Arc

namespace PlaneTest

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Geo
open PlaneAnchor.Arc

/-- The disc integrand with its change of speed equals the affine
rescaling of the density of the whole marked loop. -/
theorem chartDensity_arc {Y : SchFT ℂ} {g : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))} {a b : ℝ}
    (X Y' p q D : Γ(Y.X, ⊤)) (cop : IsCoprime p q)
    (hρ : HasDerivAt ρ v t) (hγ : HasDerivAt γ γ' (ρ t))
    (cx : ∀ᶠ r in 𝓝 t, (g (a + (b - a) * r)).val.evalΓ X = x (s, γ (ρ r)))
    (cy : ∀ᶠ r in 𝓝 t, (g (a + (b - a) * r)).val.evalΓ Y' = y (s, γ (ρ r))) :
    let z := (s, γ (ρ t))
    let pt := (g (a + (b - a) * t)).val
    DifferentiableAt ℂ x z → DifferentiableAt ℂ y z →
    fderiv ℂ x z (0, 1) = pt.evalΓ p * C z →
    fderiv ℂ y z (0, 1) = pt.evalΓ q * C z → pt.evalΓ D = A z →
    v • (A z * C z * γ') = (b - a) • chartDensity g X Y' p q D (a + (b - a) * t) := by
  intro z pt hx hy dx dy hD
  have ex := (hasDerivAt_comp_arc s hρ hγ hx).congr_of_eventuallyEq cx
  have ey := (hasDerivAt_comp_arc s hρ hγ hy).congr_of_eventuallyEq cy
  rw [dx, ← mul_assoc] at ex
  rw [dy, ← mul_assoc] at ey
  rw [chartDensity_segment X Y' p q D cop ex ey, Complex.real_smul,
    show (g (a + (b - a) * t)).val.evalΓ D = A z from hD]
  ring

end PlaneTest
end SectionConjecture.LogBound
