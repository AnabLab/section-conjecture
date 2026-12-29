import SectionConjecture.LogBound.PlaneAnchor.StripLocation
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial
open Filter Topology
open scoped KaehlerDifferential

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F)

/-- Evaluation of a polynomial is differentiable in the time variable, with the evaluation of
the time partial derivative as derivative. -/
private lemma hasDerivAt_eval₂_splice {R : Type*} [CommRing R] (b : R →+* ℂ) (G : τ → ℂ)
    (h : MvPolynomial (Option τ) R) (s : ℂ) :
    HasDerivAt (fun w => eval₂Hom b (splice G w) h)
      (eval₂Hom b (splice G s) (pderiv none h)) s := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂Hom_C, pderiv_C, map_zero]
    exact hasDerivAt_const s (b a)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval₂Hom_X', pderiv_mul, map_add]
    cases i with
    | none =>
      rw [pderiv_X_self, map_one]
      exact hp.mul (hasDerivAt_id' s)
    | some j =>
      rw [pderiv_X_of_ne (Option.some_ne_none j), map_zero, mul_zero, add_zero]
      exact hp.mul_const (G j)

/-- Along the exponential motion `r e^t` of time, evaluation of a polynomial has the
evaluation of its Euler derivative `T ∂/∂T` as derivative. -/
private lemma hasDerivAt_eval₂_exp {R : Type*} [CommRing R] (b : R →+* ℂ) (G : τ → ℂ) (r : ℂ)
    (h : MvPolynomial (Option τ) R) :
    HasDerivAt (fun t => eval₂Hom b (splice G (r * Complex.exp t)) h)
      (eval₂Hom b (splice G (r * Complex.exp 0)) (X none * pderiv none h)) 0 := by
  rw [map_mul, eval₂Hom_X']
  exact ((hasDerivAt_eval₂_splice b G h _).comp 0
    ((Complex.hasDerivAt_exp 0).const_mul r)).congr_deriv (mul_comm _ _)

/-- Every regular function on the punctured chart is a polynomial in the coordinates times the
inverse of another one. -/
private lemma PlaneChart.exists_fraction (a : P.star.U.H.A) :
    ∃ (f g : MvPolynomial (Option τ) S.A) (w : P.star.U.H.A),
      P.star.loc.ψ (P.p g) * w = 1 ∧ a = P.star.loc.ψ (P.p f) * w := by
  let := P.star.loc.ψ.toAlgebra
  have := P.star.inlet.away
  let := P.p.toRingHom.toAlgebra
  have := P.away
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (P.p (X none)) a
  obtain ⟨m, f, hf⟩ := IsLocalization.Away.surj F y
  replace hy : a * P.star.loc.ψ (P.p (X none)) ^ n = P.star.loc.ψ y := hy
  replace hf : y * P.p F ^ m = P.p f := hf
  have hu : IsUnit (P.star.loc.ψ (P.p (X none ^ n * F ^ m))) := by
    simp only [map_mul, map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := P.star.U.H.A) _).pow n).mul
      (((IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) F).map P.star.loc.ψ).pow m)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine ⟨f, X none ^ n * F ^ m, w, hw, ?_⟩
  calc a = a * (P.star.loc.ψ (P.p (X none ^ n * F ^ m)) * w) := by rw [hw, mul_one]
    _ = P.star.loc.ψ (P.p f) * w := by
      rw [← hf]
      simp only [map_mul, map_pow, ← hy]
      ring

/-- The derivative of any regular function in the Euler direction
is represented by a regular function on the *same* punctured open. -/
theorem PlaneChart.euler_scalar (a : P.star.U.H.A) :
    ∃ e : P.star.U.H.A, ∀ (b : S.H.Pt) (G : τ → ℂ) (r : ℂ) (u : ℂ → P.star.U.H.Pt),
      (∀ᶠ t in 𝓝 (0 : ℂ), P.coords (u t) =
        eval₂Hom b.toRingHom (splice G (r * Complex.exp t))) →
      HasDerivAt (fun t => u t a) (u 0 e) 0 := by
  obtain ⟨f, g, w, hw, rfl⟩ := P.exists_fraction a
  refine ⟨P.star.loc.ψ (P.p (X none * pderiv none f * g - f * (X none * pderiv none g))) * w ^ 2,
    fun b G r u hu => ?_⟩
  have hw' (x : P.star.U.H.Pt) : P.coords x g * x w = 1 :=
    (map_mul x _ _).symm.trans ((congrArg x hw).trans (map_one x))
  have h0 : P.coords (u 0) = eval₂Hom b.toRingHom (splice G (r * Complex.exp 0)) :=
    hu.self_of_nhds
  have hd := (hasDerivAt_eval₂_exp b.toRingHom G r f).fun_div
    (hasDerivAt_eval₂_exp b.toRingHom G r g)
    (by rw [← h0]; exact left_ne_zero_of_mul_eq_one (hw' (u 0)))
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hu] with t ht
    rw [map_mul, eq_inv_of_mul_eq_one_right (hw' (u t)), ← div_eq_mul_inv]
    change P.coords (u t) f / P.coords (u t) g = _
    rw [ht]
  · rw [map_mul (u 0), map_pow (u 0), eq_inv_of_mul_eq_one_right (hw' (u 0))]
    change _ = P.coords (u 0) _ * (P.coords (u 0) g)⁻¹ ^ 2
    rw [h0]
    simp only [map_sub, map_mul]
    ring

end SectionConjecture.LogBound.PlaneAnchor
