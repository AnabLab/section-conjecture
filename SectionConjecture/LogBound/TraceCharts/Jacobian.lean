import Mathlib.Data.Matrix.Basic
import SectionConjecture.LogBound.TraceCharts.Principal

/-!
# Removing the linear part of the centred chart equations

A fixed inverse Jacobian over the localized ring suffices. We
normalize before specializing at a lift, so the estimates on
localized coefficients also account for this inverse.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Matrix

/-- Equations centred at the marked lift. The invertible linear
part in the unknowns is on the left. Each remaining term either
uses an input or has degree at least two in the unknowns. -/
structure Equations (R : Type) [CommRing R] where
  d : R
  n : ℕ
  m : ℕ
  J : (Matrix (Fin m) (Fin m) (Localization.Away d))ˣ
  I : Type
  [finite : Fintype I]
  a : I → Fin n → ℕ
  b : I → Fin m → ℕ
  weight : ∀ i, 2 ≤ 2 * (∑ j, a i j) + ∑ j, b i j
  coeff : I → Fin m → Localization.Away d

attribute [local instance] Equations.finite Presentation.finite

namespace Equations

variable {R : Type} [CommRing R] (E : Equations R)

/-- Multiply each coefficient vector by the inverse Jacobian. -/
def normalized : Presentation R where
  d := E.d
  I := E.I × Fin E.m
  n := E.n
  m := E.m
  M := Terms.monomials (fun i => E.a i.1) (fun i => E.b i.1)
    (fun i => Pi.single i.2 1) (fun i => E.weight i.1)
  coeff i := (E.J.inv *ᵥ E.coeff i.1) i.2

/-- The original polynomial right hand side at a specialization. -/
def rhs (ψ : Localization.Away E.d →+* ℂ) (x : Fin E.n → ℂ) (y : Fin E.m → ℂ) :
    Fin E.m → ℂ :=
  ∑ i, ((∏ j, x j ^ E.a i j) * (∏ j, y j ^ E.b i j)) • (ψ ∘ E.coeff i)

private theorem eval_normalized (ψ : Localization.Away E.d →+* ℂ)
    (x : Fin E.n → ℂ) (y : Fin E.m → ℂ) :
    E.normalized.M.eval (ψ ∘ E.normalized.coeff) x y =
      ψ.mapMatrix E.J.inv *ᵥ E.rhs ψ x y := by
  change (∑ i : E.I × Fin E.m, ψ ((E.J.inv *ᵥ E.coeff i.1) i.2) •
    (((∏ j, x j ^ E.a i.1 j) * (∏ j, y j ^ E.b i.1 j)) • Pi.single i.2 (1 : ℂ))) = _
  rw [Fintype.sum_prod_type, rhs, mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_smul]
  ext k
  simp [Finset.sum_apply, Pi.single_apply, RingHom.map_mulVec, mul_comm]

/-- On specialization the two equations have precisely the same
solutions, including the uniqueness ball of the implicit function. -/
theorem eq_iff (ψ : Localization.Away E.d →+* ℂ)
    (x : Fin E.n → ℂ) (y : Fin E.m → ℂ) :
    ψ.mapMatrix E.J.val *ᵥ y = E.rhs ψ x y ↔
      y = E.normalized.M.eval (ψ ∘ E.normalized.coeff) x y := by
  rw [eval_normalized]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, ← map_mul, E.J.inv_val, map_one, one_mulVec]
  · intro h
    refine (congrArg (fun v => ψ.mapMatrix E.J.val *ᵥ v) h).trans ?_
    rw [mulVec_mulVec, ← map_mul, E.J.val_inv, map_one, one_mulVec]

/-- Read the analytic solution on the selected chart in the original
polynomial coordinates, with local uniqueness in the unknowns. -/
theorem solution {C L : ℝ} {φ : R →+* ℂ} (h : E.normalized.Solved C L φ) :
    ∃ ψ : Localization.Away E.d →+* ℂ,
      ψ.comp (algebraMap R (Localization.Away E.d)) = φ ∧
      ∃ f : (Fin E.n → ℂ) → Fin E.m → ℂ, f 0 = 0 ∧
        AnalyticOnNhd ℂ f (Metric.ball 0 (Real.exp (-C * (1 + L)))) ∧
        ∃ η ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Metric.ball 0 (Real.exp (-C * (1 + L))),
          ‖f x‖ < η ∧ ∀ y, ‖y‖ < η →
            (ψ.mapMatrix E.J.val *ᵥ y = E.rhs ψ x y ↔ f x = y) := by
  obtain ⟨-, ψ, hψ, -, f, h0, ha, η, hη, hf⟩ := h
  exact ⟨ψ, hψ, f, h0, ha, η, hη, fun x hx =>
    ⟨(hf x hx).1, fun y hy => (E.eq_iff ψ x y).trans ((hf x hx).2 y hy)⟩⟩

end Equations
end
end SectionConjecture.LogBound.TraceCharts
