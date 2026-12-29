import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Pulling a plane differential back to a nodal chart

Write the plane equation in the chart as `b (u v - w)`. The vector
`(0,u,-v)` differentiates in logarithmic time on the fibre. Its image
in the plane is `(F_y,-F_x)` times the Jacobian divided by `b`.
The resulting coefficient is holomorphic even at the node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Determinant in the two vertical coordinates, in the order u, v. -/
def jacobian (x y : Y × ℂ × ℂ → ℂ) (z : Y × ℂ × ℂ) : ℂ :=
  fderiv ℂ x z (0, 1, 0) * fderiv ℂ y z (0, 0, 1) -
  fderiv ℂ x z (0, 0, 1) * fderiv ℂ y z (0, 1, 0)

/-- Coefficient of du/u for the plane differential A dx/F_y. -/
def density (A x y b : Y × ℂ × ℂ → ℂ) (z : Y × ℂ × ℂ) : ℂ :=
  A z * jacobian x y z / b z

variable {z : Y × ℂ × ℂ} {A x y b F : Y × ℂ × ℂ → ℂ} {w : Y → ℂ} {p q : ℂ}

private lemma analyticAt_partial (hx : AnalyticAt ℂ x z) (d : Y × ℂ × ℂ) :
    AnalyticAt ℂ (fun t => fderiv ℂ x t d) z :=
  ((ContinuousLinearMap.apply ℂ ℂ d).analyticAt _).comp hx.fderiv

/-- The vertical Jacobian depends holomorphically on all the parameters. -/
theorem analyticAt_jacobian (hx : AnalyticAt ℂ x z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (jacobian x y) z :=
  ((analyticAt_partial hx (0, 1, 0)).mul (analyticAt_partial hy (0, 0, 1))).sub
    ((analyticAt_partial hx (0, 0, 1)).mul (analyticAt_partial hy (0, 1, 0)))

/-- The plane form gives an analytic coefficient where the local factor is a unit. -/
theorem analyticAt_density (hA : AnalyticAt ℂ A z) (hx : AnalyticAt ℂ x z)
    (hy : AnalyticAt ℂ y z) (hb : AnalyticAt ℂ b z) (hn : b z ≠ 0) :
    AnalyticAt ℂ (density A x y b) z :=
  (hA.mul (analyticAt_jacobian hx hy)).div hb hn

private lemma vertical_apply (L : Y × ℂ × ℂ →L[ℂ] ℂ) (a d : ℂ) :
    L (0, a, d) = a * L (0, 1, 0) + d * L (0, 0, 1) := by
  have h : ((0, a, d) : Y × ℂ × ℂ) =
      a • ((0, 1, 0) : Y × ℂ × ℂ) + d • ((0, 0, 1) : Y × ℂ × ℂ) := by
    simp [Prod.smul_mk]
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Differentiate the identity along a line in the fibre coordinates.
The base is fixed, so there is no regularity hypothesis on w. -/
private lemma vertical_line
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z)
    (hb : DifferentiableAt ℂ b z) (hF : DifferentiableAt ℂ F (z.1, x z, y z))
    (he : ∀ᶠ t in 𝓝 z, F (t.1, x t, y t) = b t * (t.2.1 * t.2.2 - w t.1))
    (hz : z.2.1 * z.2.2 = w z.1)
    (hp : p = fderiv ℂ F (z.1, x z, y z) (0, 0, 1))
    (hq : q = -fderiv ℂ F (z.1, x z, y z) (0, 1, 0)) (a d : ℂ) :
    -q * fderiv ℂ x z (0, a, d) + p * fderiv ℂ y z (0, a, d) =
      b z * (a * z.2.2 + z.2.1 * d) := by
  let U := fun t : ℂ => z.2.1 + t * a
  let V := fun t : ℂ => z.2.2 + t * d
  let γ := fun t => (z.1, U t, V t)
  have hu : HasDerivAt U a 0 := by
    simpa [U] using ((hasDerivAt_id (0 : ℂ)).mul_const a).const_add z.2.1
  have hv : HasDerivAt V d 0 := by
    simpa [V] using ((hasDerivAt_id (0 : ℂ)).mul_const d).const_add z.2.2
  have hγ : HasDerivAt γ (0, a, d) 0 :=
    (hasDerivAt_const _ _).prodMk (hu.prodMk hv)
  have h₀ : γ 0 = z := by simp [γ, U, V]
  have dx := hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h₀.symm
  have dy := hy.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h₀.symm
  have db := hb.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h₀.symm
  have left := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const _ z.1).prodMk (dx.prodMk dy)) (by simp [h₀])
  have right := db.mul ((hu.mul hv).sub_const (w z.1))
  have tend : Tendsto γ (𝓝 0) (𝓝 z) := h₀ ▸ hγ.continuousAt
  have eq := left.unique (right.congr_of_eventuallyEq (tend.eventually he))
  rw [vertical_apply, ← hp, ← neg_eq_iff_eq_neg.mpr hq] at eq
  simp only [Function.comp_apply, h₀, Pi.mul_apply, show U 0 = z.2.1 by simp [U],
    show V 0 = z.2.2 by simp [V], hz, sub_self, mul_zero, zero_add] at eq
  convert eq using 1
  ring

/-- The two gradient equations hold on the whole fibre, including the axes. -/
theorem vertical_equations
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z)
    (hb : DifferentiableAt ℂ b z) (hF : DifferentiableAt ℂ F (z.1, x z, y z))
    (he : ∀ᶠ t in 𝓝 z, F (t.1, x t, y t) = b t * (t.2.1 * t.2.2 - w t.1))
    (hz : z.2.1 * z.2.2 = w z.1)
    (hp : p = fderiv ℂ F (z.1, x z, y z) (0, 0, 1))
    (hq : q = -fderiv ℂ F (z.1, x z, y z) (0, 1, 0)) :
    -q * fderiv ℂ x z (0, 1, 0) + p * fderiv ℂ y z (0, 1, 0) = b z * z.2.2 ∧
    -q * fderiv ℂ x z (0, 0, 1) + p * fderiv ℂ y z (0, 0, 1) = b z * z.2.1 := by
  have h := vertical_line hx hy hb hF he hz hp hq
  exact ⟨by simpa using h 1 0, by simpa using h 0 1⟩

/-- Jacobian identity for the logarithmic tangent. -/
theorem vertical_tangent
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z)
    (hb : DifferentiableAt ℂ b z) (hF : DifferentiableAt ℂ F (z.1, x z, y z))
    (he : ∀ᶠ t in 𝓝 z, F (t.1, x t, y t) = b t * (t.2.1 * t.2.2 - w t.1))
    (hz : z.2.1 * z.2.2 = w z.1)
    (hp : p = fderiv ℂ F (z.1, x z, y z) (0, 0, 1))
    (hq : q = -fderiv ℂ F (z.1, x z, y z) (0, 1, 0)) (hn : b z ≠ 0) :
    fderiv ℂ x z (0, z.2.1, -z.2.2) = p * jacobian x y z / b z ∧
    fderiv ℂ y z (0, z.2.1, -z.2.2) = q * jacobian x y z / b z := by
  obtain ⟨hu, hv⟩ := vertical_equations hx hy hb hF he hz hp hq
  rw [vertical_apply, vertical_apply (fderiv ℂ y z), jacobian,
    eq_div_iff hn, eq_div_iff hn]
  constructor
  · linear_combination fderiv ℂ x z (0, 0, 1) * hu - fderiv ℂ x z (0, 1, 0) * hv
  · linear_combination fderiv ℂ y z (0, 0, 1) * hu - fderiv ℂ y z (0, 1, 0) * hv

end SectionConjecture.LogBound.PlaneAnchor.Node
