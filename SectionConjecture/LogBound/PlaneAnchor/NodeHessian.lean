import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Hessian of a plane germ in quadratic form

A quadratic expansion with analytic coefficients determines the second
derivative from the values of its coefficients at the origin.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

private theorem hessian_sum {f g h : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (e : ∀ᶠ z in 𝓝 0, f z = f 0 + (g z + h z)) (u v : ℂ × ℂ) :
    fderiv ℂ (fderiv ℂ f) 0 u v =
      fderiv ℂ (fderiv ℂ g) 0 u v + fderiv ℂ (fderiv ℂ h) 0 u v := by
  have ef : f =ᶠ[𝓝 0] fun z => f 0 + ((g + h) z) := e
  have ed : fderiv ℂ f =ᶠ[𝓝 0] fderiv ℂ g + fderiv ℂ h := by
    filter_upwards [ef.fderiv (𝕜 := ℂ), hg.eventually_analyticAt, hh.eventually_analyticAt]
      with z hz hgz hhz
    rw [hz, fderiv_const_add, fderiv_add hgz.differentiableAt hhz.differentiableAt]
    rfl
  rw [ed.fderiv_eq, fderiv_add hg.fderiv.differentiableAt hh.fderiv.differentiableAt]
  rfl

private theorem hessian_product {g h : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (g₀ : g 0 = 0) (h₀ : h 0 = 0) (u v : ℂ × ℂ) :
    fderiv ℂ (fderiv ℂ (g * h)) 0 u v =
      fderiv ℂ g 0 u * fderiv ℂ h 0 v + fderiv ℂ h 0 u * fderiv ℂ g 0 v := by
  have ed : fderiv ℂ (g * h) =ᶠ[𝓝 0] g • fderiv ℂ h + h • fderiv ℂ g := by
    filter_upwards [hg.eventually_analyticAt, hh.eventually_analyticAt] with z hgz hhz
    exact fderiv_mul hgz.differentiableAt hhz.differentiableAt
  have dg := hg.differentiableAt
  have dh := hh.differentiableAt
  have dg' := hg.fderiv.differentiableAt
  have dh' := hh.fderiv.differentiableAt
  rw [ed.fderiv_eq, fderiv_add (dg.smul dh') (dh.smul dg'), fderiv_smul dg dh',
    fderiv_smul dh dg', g₀, h₀, zero_smul, zero_smul, zero_add, zero_add]
  rfl

variable {f a b c : ℂ × ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hc : AnalyticAt ℂ c 0)
    (h : ∀ᶠ z in 𝓝 0, f z = f 0 + (a z * z.1 ^ 2 + b z * z.1 * z.2 + c z * z.2 ^ 2))

include ha hb hc h

/-- The Hessian evaluated on two arbitrary directions of the plane. -/
theorem hessian_quadratic (u v : ℂ × ℂ) :
    fderiv ℂ (fderiv ℂ f) 0 u v =
      2 * a 0 * u.1 * v.1 + b 0 * (u.1 * v.2 + u.2 * v.1) + 2 * c 0 * u.2 * v.2 := by
  have hx : AnalyticAt ℂ (Prod.fst : ℂ × ℂ → ℂ) 0 := analyticAt_fst
  have hy : AnalyticAt ℂ (Prod.snd : ℂ × ℂ → ℂ) 0 := analyticAt_snd
  have hg := (ha.mul hx).add (hb.mul hy)
  have hk := hc.mul hy
  rw [hessian_sum (hg.mul hx) (hk.mul hy) _ u v,
    hessian_product hg hx (by simp) rfl, hessian_product hk hy (by simp) rfl,
    fderiv_add (ha.mul hx).differentiableAt (hb.mul hy).differentiableAt,
    fderiv_mul ha.differentiableAt hx.differentiableAt,
    fderiv_mul hb.differentiableAt hy.differentiableAt,
    fderiv_mul hc.differentiableAt hy.differentiableAt, fderiv_fst, fderiv_snd]
  · simp
    ring
  · filter_upwards [h] with z hz
    rw [hz]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring

/-- The mixed entries both equal the coefficient of the product term. -/
theorem hessian_entries :
    fderiv ℂ (fderiv ℂ f) 0 (1, 0) (1, 0) = 2 * a 0 ∧
    fderiv ℂ (fderiv ℂ f) 0 (0, 1) (0, 1) = 2 * c 0 ∧
    fderiv ℂ (fderiv ℂ f) 0 (1, 0) (0, 1) = b 0 ∧
    fderiv ℂ (fderiv ℂ f) 0 (0, 1) (1, 0) = b 0 := by
  simp [hessian_quadratic ha hb hc h]

end SectionConjecture.LogBound.PlaneAnchor.Node
