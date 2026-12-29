import SectionConjecture.LogBound.Coding.BasisInsertion
import SectionConjecture.LogBound.Coding.FixedTransmission
import SectionConjecture.LogBound.Coding.UnitPrimitive

/-!
# A single pair of switches before varying the clearing denominator

Proof-Bands §3, pocode 85–193. Choose the primitive element and
the common clearing integer before the level, the arc polynomial,
the denominator and the embedding. Both changes then transmit at
one price and realize their jets on the same output variables.
-/

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open MvPolynomial Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Arith Groups PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open IntermediateField

variable {V : FI} {R : ℕ}

/-- The fixed part of the switch data. Neither the payload nor its
denominator enters the two integral equations. -/
structure Pair (V : FI) {F : Type} [Field F] [NumberField F] (p : Nat.Primes) (θ : F) (R : ℕ) where
  β : F
  integral : IsIntegral ℤ β
  primitive : ℚ⟮β⟯ = ⊤
  unit : ∀ σ : F →+* completedAt (some p), ‖σ β‖ = 1
  fixed : MvPolynomial (Key (arity V)) ℚ
  constant : ∀ (σ : F →ₐ[ℚ] ℂ) (z : output V → ℂ), z (.inl (.inr ())) = σ β →
    ∀ d : ℕ, d ≤ R → aeval (letter d z ∘ port) fixed =
      algebraMap ℂ (Equations.Jet.Ambient.Space ℂ (output V) d) (σ θ)
  a : ℕ
  positive : 0 < a
  W : ℝ
  nonneg : 0 ≤ W
  cleared : ∀ U ∈ ({-1, difference fixed} : Set (MvPolynomial (Key (arity V)) ℚ)),
    ∃ s : MvPolynomial (Motion (arity V)) ℤ,
      map (algebraMap ℤ ℚ) s = C (a : ℚ) * -switchAt U (switchPoly R) ∧ charge R U s ≤ W

namespace Pair

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {θ : F}

/-- Both switches use the same fixed multiplier. Its prime divisors
have no bearing on the choice of the moving denominator. -/
theorem exists_pair (V : FI) (p : Nat.Primes) (θ : F) (hR : 0 < R) :
    Nonempty (Pair V p θ R) := by
  obtain ⟨β, hi, hp, hu⟩ := Interpolation.basis_centre F p
  obtain ⟨b, a, ha, hb, he⟩ := Interpolation.theta_switches V hp θ hR
  obtain ⟨s, hs⟩ := he (-1) (by simp)
  obtain ⟨t, ht⟩ := he (difference b) (by simp)
  let W := max 0 (max (charge R (-1) s) (charge R (difference b) t))
  refine ⟨⟨β, hi, hp, hu, b, hb, a, ha, W, le_max_left .., ?_⟩⟩
  rintro _ (rfl | h)
  · exact ⟨s, hs, (le_max_left ..).trans (le_max_right ..)⟩
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨t, ht, (le_max_right ..).trans (le_max_right ..)⟩

variable (q : Pair V p θ R) {r : ℕ}

/-- Every varying numerator of the indicated size can be used for
either change. The output identities hold simultaneously on every
order of the ambient jets. -/
theorem transmit (B : Band) (hr : 0 < r) (hR : r ≤ R) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ k : ℝ in atTop,
      ∀ U ∈ ({-1, difference q.fixed} : Set (MvPolynomial (Key (arity V)) ℚ)),
      ∀ {D : ℕ} {f : Payload V} {m : MvPolynomial (Option (withBasis V).α) ℤ},
      0 < D → map (algebraMap ℤ ℚ) m = C (D : ℚ) * f →
      (f.totalDegree : ℝ) ≤ c * ramp B k → log D ≤ c * ramp B k →
      D * ‖f‖ ≤ exp (c * ramp B k) →
      ∃ u, Transmits B k (q.W + c) D q.a r R U f u := by
  filter_upwards [fixed_transmission V B hr hR hc q.nonneg] with k h
  intro U hU D f m hD hm hd hden hf
  obtain ⟨s, hs, hw⟩ := q.cleared U hU
  exact h hs hw hD hm hd hden hf

variable {B : Band} {k c : ℝ} {D d : ℕ} {f : Payload V}
  {u : IntegerEncodingPolynomial (arity V)} {z : output V → ℂ}
  (b : Base D (code B true r R k).H z) (hd : d ≤ R)

open Equations.Jet

include hd

/-- The first operation with the prescribed multiplier on the physical
centres. The denominator and the jet order can still vary. -/
theorem first_reading (hR : 1 ≤ R) (h : Transmits B k c D q.a r R (-1) f u) :
    let v := (r - 1).factorial * response (letter d z) r (code B true r R k).K u
    (z (.inr 4) = 2 → v = 0) ∧
    (z (.inr 4) = 1 → v = (b.unit R d).val *
      (q.a * aeval (Ambient.coord d z ∘ position V) f)) :=
  first b hd hR (h.2.2 d)

/-- The second reading at the moving and final endpoints, with θ
supplied by the single rational interpolant chosen before the level. -/
theorem second_reading (σ : F →ₐ[ℚ] ℂ) (hz : z (.inl (.inr ())) = σ q.β)
    (h : Transmits B k c D q.a r R (difference q.fixed) f u) :
    let v := (r - 1).factorial * response (letter d z) r (code B true r R k).K u
    (z (.inr 4) = 1 + σ θ - z (.inr 0) → v = 0) ∧
    (z (.inr 4) = 1 → v = (b.unit R d).val *
      (-((letter d z .t - algebraMap ℂ (Ambient.Space ℂ (output V) d) (σ θ)) ^ (2 * R - 1)) *
        (q.a * aeval (Ambient.coord d z ∘ position V) f))) :=
  second b hd (q.constant σ z hz d hd) (h.2.2 d)

end Pair
end
end SectionConjecture.LogBound.Coding.OutputJets
