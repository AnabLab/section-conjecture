import SectionConjecture.LogBound.Coding.BasisPolynomials

/-!
# Input prices for the finite identity over the fixed number field

Proof-Bands §3 and pocode 121–162. Pass from the conjugate norm sums
to the total degree, denominator and norm of the rational payload.
On the shared terms put the fixed switch multiplier into the payload.
On the two changes it is already in the switch itself.
-/

namespace SectionConjecture.LogBound.Coding.Components.Polynomials

noncomputable section

open MvPolynomial Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {F : Type} [Field F] [NumberField F] {V : FI} {β θ : F} {p : Nat.Primes}
  {R r : ℕ} (b : Polynomials V β R) (a : ℕ) (f : MvPolynomial (Option V.α) F)

/-- Include a fixed integer when the switch is absent. -/
def scaled : Payload V := C (a : ℚ) * b.expand f

def cost (c : ℝ) := c + b.degree + a * b.price

theorem cost_le {c : ℝ} : c ≤ b.cost a c :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) b.price_nonneg))

theorem scaled_clear {D : ℕ} (h : ∀ m, IsIntegral ℤ (D * f.coeff m)) :
    ∃ q : MvPolynomial (Option (withBasis V).α) ℤ,
      map (algebraMap ℤ ℚ) q = C (D : ℚ) * b.scaled a f := by
  obtain ⟨q, hq⟩ := b.expand_clear f h
  refine ⟨C (a : ℤ) * q, ?_⟩
  rw [map_mul, map_C, eq_intCast, Int.cast_natCast, hq, scaled, mul_left_comm]

/-- Price both cases in terms of the original algebraic data.
Use t = k^(τ₁/2) or k^(1−a₋/2), respectively. -/
theorem scaled_price {D : ℕ} {c t : ℝ} (ht : 1 ≤ t) (hd : (f.totalDegree : ℝ) ≤ c * t)
    (h : D * (∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom f‖) ≤ exp (c * t)) :
    ((b.scaled a f).totalDegree : ℝ) ≤ b.cost a c * t ∧
    D * ‖b.scaled a f‖ ≤ exp (b.cost a c * t) := by
  have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) b.price_nonneg
  have hb := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) b.degree) ht
  have hw := le_mul_of_one_le_right ha ht
  constructor
  · have hg : (b.scaled a f).totalDegree ≤ b.degree + f.totalDegree := by
      refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C, zero_add]
      exact b.expand_degree f
    have hl := Nat.cast_le (α := ℝ) |>.mpr hg
    rw [Nat.cast_add] at hl
    unfold cost
    linarith only [hb, hw, ha, hl, hd]
  · have he : ‖b.scaled a f‖ ≤ a * (b.price * ∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom f‖) :=
      norm_mul_le_of_le (by rw [norm_C, ← Rat.norm_cast_real, Rat.cast_natCast, norm_natCast])
        (b.expand_norm f)
    refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc (a : ℝ), mul_left_comm]
    refine (mul_le_mul_of_nonneg_left h ha).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp _)) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    unfold cost
    linarith only [hw, hb, Nat.cast_nonneg (α := ℝ) b.degree]

/-- The same integer a serves every term of the finite code. The
moving denominator D is unchanged. -/
theorem transmit_extra (B : Band) (q : Pair V p θ R) (b : Polynomials V q.β R)
    (hr : 0 < r) (hR : r ≤ R) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ k : ℝ in atTop,
      ∀ U ∈ ({-1, difference q.fixed} : Set (MvPolynomial (Key (arity V)) ℚ)),
      ∀ {D : ℕ} {f : MvPolynomial (Option V.α) F},
      0 < D → (∀ m, IsIntegral ℤ (D * f.coeff m)) →
      (f.totalDegree : ℝ) ≤ c * ramp B k → log D ≤ c * ramp B k →
      D * (∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom f‖) ≤ exp (c * ramp B k) →
      ∃ u, Transmits B k (q.W + b.cost 1 c) D q.a r R U (b.expand f) u := by
  filter_upwards [eventually_ge_atTop 1, q.transmit B hr hR (hc.trans (b.cost_le 1))] with k hk h
  intro U hU D f hD hi hd hden hf
  obtain ⟨m, hm⟩ := b.expand_clear f hi
  have ht := code.ramp_one B hk
  have hv := b.scaled_price 1 f ht hd hf
  simp only [scaled, Nat.cast_one, map_one, one_mul] at hv
  exact h U hU hD hm hv.1 (hden.trans (mul_le_mul_of_nonneg_right
    (b.cost_le 1) (zero_le_one.trans ht))) hv.2

end
end SectionConjecture.LogBound.Coding.Components.Polynomials
