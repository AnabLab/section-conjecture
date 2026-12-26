import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic

/-!
# Removing the pole of the logarithmic derivative on plots

A period matrix near a face has the form `(1 + (τ + b z) A) U(z, w)`, where `A ^ 2 = 0`, the
regular factor `U` is analytic and invertible at the origin, `z` is plot time and `w` is the
transverse parameter. The sheet `τ` may depend on `w` in an arbitrary way. If the derivative of the
period in `z` at `z = 0` is the period times `G(w)` for all small `w ≠ 0`, then `G` extends
analytically over `w = 0`, by `T(w) = U(0, w)⁻¹ (∂U/∂z (0, w) + b A U(0, w))`.

This is step C2.12 of the plan on issue #2721 (work item #3392).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Filter Topology Matrix

namespace FaceConnection

variable {n : Type}

/-- The matrix of derivatives of `U` in the first variable at the point `(0, w)`. -/
def timeDeriv (U : ℂ × ℂ → Matrix n n ℂ) (w : ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => fderiv ℂ (fun y => U y i j) (0, w) (1, 0)

/-- Restricting an analytic function of two variables to the axis `z = 0` keeps it analytic. -/
theorem analyticAt_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → E} (hf : AnalyticAt ℂ f (0, 0)) :
    AnalyticAt ℂ (fun w : ℂ => f (0, w)) 0 :=
  hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

/-- The matrix of derivatives in the first variable is analytic along the axis. -/
theorem analyticAt_timeDeriv {U : ℂ × ℂ → Matrix n n ℂ}
    (hu : ∀ i j, AnalyticAt ℂ (fun y => U y i j) (0, 0)) (i j : n) :
    AnalyticAt ℂ (fun w => timeDeriv U w i j) 0 :=
  ((ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)).analyticAt _).comp
    (analyticAt_axis (hu i j).fderiv)

/-- Where `U` is analytic, `timeDeriv` is its derivative in the first variable. -/
theorem hasDerivAt_time {U : ℂ × ℂ → Matrix n n ℂ} {w : ℂ} {i j : n}
    (hu : AnalyticAt ℂ (fun y => U y i j) (0, w)) :
    HasDerivAt (fun z : ℂ => U (z, w) i j) (timeDeriv U w i j) 0 :=
  HasFDerivAt.comp_hasDerivAt (f := fun z : ℂ => (z, w)) (0 : ℂ)
    hu.differentiableAt.hasFDerivAt ((hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) w))

variable [Fintype n] [DecidableEq n]

/-- The product rule for the period `(1 + (τ + b z) A) U(z, w)` at `z = 0`. -/
theorem hasDerivAt_period (A : Matrix n n ℂ) (b τ : ℂ) {U : ℂ × ℂ → Matrix n n ℂ} {w : ℂ}
    (hu : ∀ i j, AnalyticAt ℂ (fun y => U y i j) (0, w)) (i j : n) :
    HasDerivAt (fun z : ℂ => ((1 + (τ + b * z) • A) * U (z, w)) i j)
      ((b • (A * U (0, w)) + (1 + τ • A) * timeDeriv U w) i j) 0 := by
  have hc (k : n) : HasDerivAt (fun z : ℂ => (1 + (τ + b * z) • A) i k) (b * A i k) 0 := by
    have h := (HasDerivAt.mul_const (((hasDerivAt_id (0 : ℂ)).const_mul b).const_add τ)
      (A i k)).const_add ((1 : Matrix n n ℂ) i k)
    simpa using h
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hc k).mul (hasDerivAt_time (hu k j))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp [Matrix.mul_apply, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · simp [Matrix.mul_apply]

/-- Multiplication by `1 - τ A` removes the initial sheet and fixes `A`, as `A ^ 2 = 0`. -/
theorem cancel_sheet {A : Matrix n n ℂ} (hsq : A ^ 2 = 0) (b τ : ℂ) {V D G : Matrix n n ℂ}
    (h : b • (A * V) + (1 + τ • A) * D = (1 + τ • A) * V * G) :
    D + b • (A * V) = V * G := by
  have hA : A * A = 0 := by rw [← sq, hsq]
  have h1 : (1 - τ • A) * (1 + τ • A) = 1 := by
    simp [sub_mul, mul_add, hA]
  have h2 : (1 - τ • A) * (b • (A * V)) = b • (A * V) := by
    simp [sub_mul, ← mul_assoc, hA]
  calc D + b • (A * V)
      = (1 - τ • A) * (b • (A * V) + (1 + τ • A) * D) := by
        rw [mul_add, h2, ← mul_assoc, h1, one_mul, add_comm]
    _ = V * G := by rw [h, ← mul_assoc, ← mul_assoc, h1, one_mul]

end FaceConnection

/-- Untwist the logarithmic derivative, allowing an arbitrary initial
sheet for each nonzero w. U is already pulled back along the chosen
family of plots. The first variable is plot time. -/
theorem face_connection {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hsq : A ^ 2 = 0) (b : ℂ)
    (U : ℂ × ℂ → Matrix n n ℂ) (G : ℂ → Matrix n n ℂ)
    (hu : ∀ i j, AnalyticAt ℂ (fun y => U y i j) (0, 0))
    (hunit : IsUnit (U (0, 0)))
    (hplot : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ τ : ℂ, ∀ i j,
      HasDerivAt (fun z : ℂ => ((1 + (τ + b * z) • A) * U (z, w)) i j)
        (((1 + τ • A) * U (0, w) * G w) i j) 0) :
    ∃ T : ℂ → Matrix n n ℂ, (∀ i j, AnalyticAt ℂ (fun w => T w i j) 0) ∧
      (∀ᶠ w in 𝓝[≠] (0 : ℂ), T w = G w) ∧
      ∀ i j, HasDerivAt (fun z : ℂ => U (z, 0) i j)
        ((U (0, 0) * T 0 - b • (A * U (0, 0))) i j) 0 := by
  have hdet : (U (0, 0)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  have hV (i j : n) : AnalyticAt ℂ (fun w => U (0, w) i j) 0 :=
    FaceConnection.analyticAt_axis (hu i j)
  have hAV := OAI.NumberTheory.Transcendence.analyticAt_matrix_mul (fun _ : ℂ => A)
    (fun w => U (0, w)) (fun _ _ => analyticAt_const) hV
  refine ⟨fun w => (U (0, w))⁻¹ * (FaceConnection.timeDeriv U w + b • (A * U (0, w))),
    ?_, ?_, fun i j => ?_⟩
  · exact OAI.NumberTheory.Transcendence.analyticAt_matrix_mul _ _
      (OAI.NumberTheory.Transcendence.analyticAt_matrix_inv _ hV hdet) fun i j =>
        (FaceConnection.analyticAt_timeDeriv hu i j).add (analyticAt_const.mul (hAV i j))
  · have hdet' : ∀ᶠ w in 𝓝 (0 : ℂ), (U (0, w)).det ≠ 0 :=
      (OAI.NumberTheory.Transcendence.analyticAt_det _ hV).continuousAt.eventually_ne hdet
    have hu' : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun y => U y i j) (0, w) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have hc : ContinuousAt (fun w : ℂ => ((0 : ℂ), w)) 0 := by fun_prop
      exact hc.eventually (hu i j).eventually_analyticAt
    filter_upwards [hplot, hdet'.filter_mono nhdsWithin_le_nhds,
      hu'.filter_mono nhdsWithin_le_nhds] with w ⟨τ, hτ⟩ hw hanalytic
    have h := FaceConnection.cancel_sheet hsq b τ (Matrix.ext fun i j =>
      (FaceConnection.hasDerivAt_period A b τ hanalytic i j).unique (hτ i j))
    rw [h, Matrix.nonsing_inv_mul_cancel_left _ _ hw.isUnit]
  · rw [Matrix.mul_nonsing_inv_cancel_left _ _ hdet.isUnit, add_sub_cancel_right]
    exact FaceConnection.hasDerivAt_time (hu i j)

end SectionConjecture.LogBound.PlaneAnchor
