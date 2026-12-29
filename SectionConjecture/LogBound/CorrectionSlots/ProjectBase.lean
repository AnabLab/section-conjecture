import SectionConjecture.LogBound.CorrectionSlots.ProjectLetters
import SectionConjecture.LogBound.Coding.ArcTransmission

/-!
# The preserved multiplier and bracket jets

Pocode 148–193. The actual normalization uses only the ramp and
the factorial letter. The brackets use only time. These jets all
survive projection, with the same denominator and normalization.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Equations.Jet JointPlan.Centres FactorialColumns MvPolynomial Components.Polynomials
open Brackets Scales

variable {V : FI} {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {θ : F} {D J R d n : ℕ} {z : output V → ℂ}

theorem Base.reset (b : Base D J z) : Base D J (reset (pointSlots V) z) := by
  exact ⟨by rw [reset_aux, b.binary], by rw [reset_aux]; exact b.ramp,
    by rw [reset_aux, b.denominator], by rw [reset_aux, b.factorial], b.positive⟩

theorem project_unit (b : Base D J z) (R d : ℕ) :
    project d (pointSlots V) (b.reset.unit R d).val = (b.unit R d).val := by
  rw [b.reset.unit_val, b.unit_val, map_mul, map_pow, map_mul, map_natCast]
  simp only [letter]
  rw [project_aux z d 2, project_aux z d 5]

theorem project_value (σ : F →ₐ[ℚ] ℂ) (z : output V → ℂ) (d : ℕ)
    (f : PowerSeries F) (n : ℕ) :
    project d (pointSlots V) (value σ (reset (pointSlots V) z) d (bracket V.α f n)) =
      value σ z d (bracket V.α f n) := by
  simp only [value, bracket, map_sum, map_C, map_X, ← C_mul_X_pow_eq_monomial,
    map_mul, map_pow, eval_C, eval_X, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show point V none = none by rfl, show position V none = .inr 0 by rfl, project_aux,
    show (((IsScalarTower.toAlgHom ℚ ℂ (Ambient.Space ℂ (output V) d)).comp σ).toRingHom
      (PowerSeries.coeff i f)) = algebraMap ℂ _ (σ (PowerSeries.coeff i f)) by rfl,
    AlgHom.commutes]

end
end SectionConjecture.LogBound.Coding.OutputJets
