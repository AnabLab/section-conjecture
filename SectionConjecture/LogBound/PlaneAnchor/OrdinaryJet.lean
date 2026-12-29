import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.LinearCombination

/-!
# Ordinary points of the plane pencil from three line restrictions

Use the vertical line and the two finite tangent slopes. The restrictions
are taken in the original plane, before any choice of analytic node chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

/-- The constant and linear terms vanish and the quadratic coefficient is c. -/
def LineJet (f : ℂ × ℂ → ℂ) (a v : ℂ × ℂ) (c : ℂ) : Prop :=
  ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = c ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), f (a + z • v) = z * z * r z

variable {f : ℂ × ℂ → ℂ} {a v : ℂ × ℂ} {c : ℂ}

/-- Read the first and second derivatives without picking a square root. -/
theorem LineJet.read (jet : LineJet f a v c) (hf : AnalyticAt ℂ f a) :
    f a = 0 ∧ fderiv ℂ f a v = 0 ∧ fderiv ℂ (fderiv ℂ f) a v v = 2 * c := by
  obtain ⟨r, hr, rfl, he⟩ := jet
  let p := fun z : ℂ => a + z • v
  have hp (z : ℂ) : HasDerivAt p v z := by
    simpa [p] using ((hasDerivAt_id' z).smul_const v).const_add a
  have hp0 : p 0 = a := by simp [p]
  have heq : (fun z => fderiv ℂ f (p z) v) =ᶠ[𝓝 (0 : ℂ)]
      fun z => (z + z) * r z + z * z * deriv r z := by
    have hcont : Tendsto p (𝓝 0) (𝓝 a) := hp0 ▸ (hp 0).continuousAt
    have h : f ∘ p =ᶠ[𝓝 (0 : ℂ)] fun z => z * z * r z := he
    filter_upwards [h.deriv, hcont.eventually hf.eventually_analyticAt,
      hr.eventually_analyticAt] with z hz h₁ h₂
    have hid := hasDerivAt_id' z
    have hl := h₁.differentiableAt.hasFDerivAt.comp_hasDerivAt z (hp z)
    have hu := (hid.fun_mul hid).fun_mul h₂.differentiableAt.hasDerivAt
    rw [← hl.deriv, hz, hu.deriv]
    simp
  refine ⟨by simpa using he.self_of_nhds, by simpa [hp0] using heq.self_of_nhds, ?_⟩
  have hleft := (hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hp 0) hp0.symm).clm_apply (hasDerivAt_const (0 : ℂ) v)
  have hid := hasDerivAt_id' (0 : ℂ)
  have hright := ((hid.add hid).fun_mul hr.differentiableAt.hasDerivAt).add
    ((hid.fun_mul hid).fun_mul hr.deriv.differentiableAt.hasDerivAt)
  have eq := hleft.unique (hright.congr_of_eventuallyEq heq)
  simpa [one_add_one_eq_two] using eq

private theorem quad_det {A B C x y : ℂ}
    (hC : C ≠ 0) (hxy : x ≠ y)
    (hx : A + 2 * B * x + C * x ^ 2 = 0)
    (hy : A + 2 * B * y + C * y ^ 2 = 0) :
    A * C - B * B ≠ 0 := by
  have ht : 2 * B + C * (x + y) = 0 := by
    apply (mul_eq_zero.mp (show (x - y) * (2 * B + C * (x + y)) = 0 by
      linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hxy)
  have hp : A - C * x * y = 0 := by linear_combination hx - x * ht
  intro h
  apply mul_ne_zero (pow_ne_zero 2 hC) (pow_ne_zero 2 (sub_ne_zero.mpr hxy))
  linear_combination 4 * C * hp + (C * (x + y) - 2 * B) * ht - 4 * h

/-- A vertical double zero and a tangent direction already force criticality. -/
theorem critical_of_lines (hf : AnalyticAt ℂ f a)
    (hv : LineJet f a (0, 1) c) {x : ℂ} (hx : LineJet f a (1, x) 0) :
    f a = 0 ∧ fderiv ℂ f a = 0 := by
  obtain ⟨h, h₀, -⟩ := hv.read hf
  refine ⟨h, ?_⟩
  have h₁ := (hx.read hf).2.1
  apply ContinuousLinearMap.ext
  intro v
  have e : v = v.1 • ((1, x) : ℂ × ℂ) + (v.2 - v.1 * x) • ((0, 1) : ℂ × ℂ) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, h₀, h₁]
  simp

/-- The two finite slopes need only be distinct. This uses no choice
of an ordering on the tangent cone. -/
theorem hessian_of_lines (hf : AnalyticAt ℂ f a)
    (hv : LineJet f a (0, 1) c) (hc : c ≠ 0) {x y : ℂ} (hxy : x ≠ y)
    (hx : LineJet f a (1, x) 0) (hy : LineJet f a (1, y) 0) :
    let H := fderiv ℂ (fderiv ℂ f) a
    H (0, 1) (0, 1) ≠ 0 ∧
      H (1, 0) (1, 0) * H (0, 1) (0, 1) - H (1, 0) (0, 1) * H (0, 1) (1, 0) ≠ 0 := by
  intro H
  let u : ℂ × ℂ := (1, 0)
  let v : ℂ × ℂ := (0, 1)
  have hC : H v v ≠ 0 := (hv.read hf).2.2 ▸ mul_ne_zero two_ne_zero hc
  have hs : H v u = H u v := hf.contDiffAt.isSymmSndFDerivAt_of_omega v u
  have test (z : ℂ) (hz : LineJet f a (1, z) 0) :
      H u u + 2 * H u v * z + H v v * z ^ 2 = 0 := by
    have ez : H (1, z) (1, z) = 0 := (hz.read hf).2.2.trans (mul_zero _)
    have h : ((1, z) : ℂ × ℂ) = u + z • v := by ext <;> simp [u, v]
    rw [h] at ez
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, hs] at ez
    linear_combination ez
  refine ⟨hC, ?_⟩
  change H u u * H v v - H u v * H v u ≠ 0
  rw [hs]
  exact quad_det hC hxy (test _ hx) (test _ hy)

open Polynomial

/-- Check a line restriction using only its coefficients through degree two. -/
theorem LineJet.of_poly (q : ℂ[X]) (he : ∀ z : ℂ, f (a + z • v) = q.eval z)
    (h₀ : q.coeff 0 = 0) (h₁ : q.coeff 1 = 0) (h₂ : q.coeff 2 = c) :
    LineJet f a v c := by
  have hd : X ^ 2 ∣ q := X_pow_dvd_iff.mpr fun d h => by
    interval_cases d
    · exact h₀
    · exact h₁
  obtain ⟨r, rfl⟩ := hd
  refine ⟨fun z => r.eval z, ?_, ?_, ?_⟩
  · clear he h₀ h₁ h₂
    induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [eval_add]
      exact hp.add hq
    | monomial n r =>
      simp only [eval_monomial]
      exact analyticAt_const.mul (analyticAt_id.pow _)
  · rw [← h₂, show 2 = 0 + 2 from rfl, coeff_X_pow_mul, coeff_zero_eq_eval_zero]
  · exact Eventually.of_forall fun z => by rw [he, eval_mul, eval_pow, eval_X, pow_two]

end SectionConjecture.LogBound.PlaneAnchor.Node
