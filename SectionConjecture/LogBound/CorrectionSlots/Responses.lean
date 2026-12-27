import SectionConjecture.LogBound.CorrectionSlots.ProjectBase

/-!
# The two correction responses on the retained letters

Pocode 148–193 and Proof-ScalarJunction. The first change still
vanishes at two and adds the bracket at one. The second still
vanishes at the moving middle endpoint and contributes the signed
odd power at one. These are identities of ambient jets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Equations.Jet JointPlan.Centres FactorialColumns MvPolynomial Components.Polynomials
open Brackets Scales

variable {V : FI} {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {θ : F} {D J R d n : ℕ} {z : output V → ℂ}

variable (q : Pair V p θ R) (b : Components.Polynomials V q.β R)
  {B : Band} {k c : ℝ} {r : ℕ} {f : PowerSeries F}
  {u : IntegerEncodingPolynomial (arity V)}
  (σ : F →ₐ[ℚ] ℂ) (hz : z (.inl (.inr ())) = σ q.β)
  (base : Base D (code B true r R k).H z) (hd : d ≤ R)

include hd hz

theorem first_response (hR : 1 ≤ R)
    (h : Transmits B k c D q.a r R (-1) (b.expand (bracket V.α f n)) u) :
    let v := (r - 1).factorial * response (letter d z) r (code B true r R k).K
      (collapse (pointLetters V) u)
    (z (.inr 4) = 2 → v = 0) ∧
    (z (.inr 4) = 1 → v = (base.unit R d).val *
      ((q.a * b.a : ℕ) * value σ z d (bracket V.α f n))) := by
  have he := first_eval q b σ ((reset_basis z).trans hz) base.reset hd hR h
  constructor
  · intro hw
    have h₀ := congrArg (project d (pointSlots V)) (he.1 ((reset_aux z _).trans hw))
    rwa [map_mul, map_natCast, project_response, map_zero] at h₀
  · intro hw
    have h₁ := congrArg (project d (pointSlots V)) (he.2 ((reset_aux z _).trans hw))
    rwa [map_mul, map_natCast, project_response, map_mul, project_unit, map_mul,
      map_natCast, project_value] at h₁

theorem second_response
    (h : Transmits B k c D q.a r R (difference q.fixed) (b.expand (bracket V.α f n)) u) :
    let v := (r - 1).factorial * response (letter d z) r (code B true r R k).K
      (collapse (pointLetters V) u)
    (z (.inr 4) = 1 + σ θ - z (.inr 0) → v = 0) ∧
    (z (.inr 4) = 1 → v = (base.unit R d).val *
      (-((letter d z .t - algebraMap ℂ (Ambient.Space ℂ (output V) d) (σ θ)) ^ (2 * R - 1)) *
        ((q.a * b.a : ℕ) * value σ z d (bracket V.α f n)))) := by
  have he := second_eval q b σ ((reset_basis z).trans hz) base.reset hd h
  constructor
  · intro hw
    have h₀ := congrArg (project d (pointSlots V)) (he.1 (by rw [reset_aux, reset_aux, hw]))
    rwa [map_mul, map_natCast, project_response, map_zero] at h₀
  · intro hw
    have h₁ := congrArg (project d (pointSlots V)) (he.2 ((reset_aux z _).trans hw))
    rw [map_mul, map_natCast, project_response, map_mul, project_unit, map_mul, map_neg,
      map_pow, map_sub, AlgHom.commutes, map_mul, map_natCast, project_value] at h₁
    rw [letter, project_aux z d 0] at h₁
    exact h₁

end
end SectionConjecture.LogBound.Coding.OutputJets
