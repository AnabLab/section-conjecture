import SectionConjecture.LogBound.Coding.ExpansionPrice

/-!
# Shared finite response of a number field polynomial

Pocode 148–193 and Proof-Bands §3. Use the fixed multiplier for
the basis polynomials and the two switches throughout. The identity
on the ordinary jets now involves the original payload in the
coefficient field, for all its conjugates at once.
-/

namespace SectionConjecture.LogBound.Coding.Components.Polynomials

noncomputable section

open MvPolynomial Filter Real Scales PriceBounds Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {F : Type} [Field F] [NumberField F] {V : FI} {θ : F} {p : Nat.Primes}
  {R r : ℕ} (q : Pair V p θ R) (b : Polynomials V q.β R)

/-- At a chosen embedding, read the ordinary polynomial on the
original point and time slots. -/
def value (σ : F →ₐ[ℚ] ℂ) (z : output V → ℂ) (d : ℕ)
    (f : MvPolynomial (Option V.α) F) :=
  let embed := (IsScalarTower.toAlgHom ℚ ℂ (Ambient.Space ℂ (output V) d)).comp σ
  MvPolynomial.eval ((Ambient.coord d z ∘ position V) ∘ point V) (map embed.toRingHom f)

/-- Same product of fixed integers on the shared column as on the
two changes. The equality includes all mixed terms of the jet. -/
theorem scaled_eval (σ : F →ₐ[ℚ] ℂ) {z : output V → ℂ} (hz : z (.inl (.inr ())) = σ q.β)
    {d : ℕ} (hd : d ≤ R) (f : MvPolynomial (Option V.α) F) :
    aeval (Ambient.coord d z ∘ position V) (b.scaled q.a f) =
      (q.a * b.a : ℕ) * value σ z d f := by
  rw [scaled, map_mul, aeval_C, map_natCast, b.expand_eval f σ hz hd, Nat.cast_mul, mul_assoc]
  rfl

private theorem room (B : Band) (C : ℝ) :
    ∀ᶠ k : ℝ in atTop, 1 ≤ k ^ (B.τ₁ / 2) ∧ C * k ^ (B.τ₁ / 2) ≤ k ^ B.τ₁ := by
  have hu : 0 < B.τ₁ / 2 := by
    have := code.upper_pos B
    unfold Band.τ₁ Band.lower
    positivity
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop hu).eventually_ge_atTop C]
    with k hk h
  have hk' := zero_lt_one.trans_le hk
  refine ⟨one_le_rpow hk hu.le, (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ k ^ (B.τ₁ / 2))).trans_eq ?_⟩
  rw [← rpow_add hk', add_halves]

/-- The shared code with the fixed clearing of the basis and switches.
The moving denominator is absent. At the output it may be set to any
value compatible with the rest of the list. -/
theorem transmit_shared (B : Band) (hr : 0 < r) (hR : r ≤ R) (c : ℝ) :
    ∀ᶠ k : ℝ in atTop,
      let g := code B false r R k
      ∀ {f : MvPolynomial (Option V.α) F}, (∀ m, IsIntegral ℤ (f.coeff m)) →
      (f.totalDegree : ℝ) ≤ c * k ^ (B.τ₁ / 2) →
      (∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom f‖) ≤ exp (c * k ^ (B.τ₁ / 2)) →
      ∃ u : IntegerEncodingPolynomial (arity V),
        ‖u‖ ≤ k ^ (5 + code.feeDegree (arity V) R) ∧
        (∀ m ∈ u.support, 0 < m .u ∧ m .u ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
          m .c = 0 ∧ m .w = 0 ∧ (m .b : ℝ) ≤ ordinary B k * m .u ∧ m .j ≤ R * m .u ∧
          (m .t : ℝ) ≤ k ^ B.τ₁ * m .u ∧ ∀ i, (m (.x i) : ℝ) ≤ k ^ B.τ₁ * m .u) ∧
        ∀ (σ : F →ₐ[ℚ] ℂ) (z : output V → ℂ), z (.inl (.inr ())) = σ q.β →
          ∀ {D} (base : Base D g.H z) (d : ℕ), d ≤ R →
            (r - 1).factorial * response (letter d z) r g.K u =
              (base.unit R d).val * ((q.a * b.a : ℕ) * value σ z d f) := by
  filter_upwards [room B (b.cost q.a c), code.transmit_shared B r R (arity V) hr hR]
    with k hk h
  intro g f hi hd hf
  obtain ⟨m, hm⟩ := b.scaled_clear q.a f (D := 1) (by simpa)
  have h1 := b.scaled_price q.a f (D := 1) hk.1 hd (by simpa using hf)
  simp only [Nat.cast_one, map_one, one_mul] at hm h1
  have he : map (algebraMap ℤ ℚ) (rename (key V) m) = rename (key V) (b.scaled q.a f) := by
    rw [map_rename, hm]
  have hw : ((rename (key V) (b.scaled q.a f)).totalDegree : ℝ) ≤ k ^ B.τ₁ :=
    (Nat.cast_le.mpr (totalDegree_rename_le _ _)).trans (h1.1.trans hk.2)
  obtain ⟨u, _, hu, hmon, hpay⟩ := h he hw ((norm_rename_le ..).trans
    (h1.2.trans (exp_le_exp.mpr hk.2)))
  refine ⟨u, hu, fun e he => ?_, ?_⟩
  · obtain ⟨hp, hK, hc, hw', hb, hj, ht, hx⟩ := hmon e he
    have hs {v : ℕ} (hv : v ≤ (rename (key V) (b.scaled q.a f)).totalDegree * e .u) :
        (v : ℝ) ≤ k ^ B.τ₁ * e .u := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _))
      exact_mod_cast hv
    exact ⟨hp, hK, hc, hw', hb, hj, hs ht, fun i => hs (hx i)⟩
  · intro σ z hz D base d hle
    rw [← scaled_eval q b σ hz hle]
    exact shared base hle (f := b.scaled q.a f) (fun _ => hpay _)

variable {B : Band} {k c : ℝ} {D d : ℕ} {f : MvPolynomial (Option V.α) F}
  {u : IntegerEncodingPolynomial (arity V)} {z : output V → ℂ}
  (σ : F →ₐ[ℚ] ℂ) (hz : z (.inl (.inr ())) = σ q.β)
  (base : Base D (code B true r R k).H z) (hd : d ≤ R)

include hd hz

/-- First change, with exactly the shared multiplier. -/
theorem first_eval (hR : 1 ≤ R)
    (h : Transmits B k c D q.a r R (-1) (b.expand f) u) :
    let v := (r - 1).factorial * response (letter d z) r (code B true r R k).K u
    (z (.inr 4) = 2 → v = 0) ∧
    (z (.inr 4) = 1 → v = (base.unit R d).val * ((q.a * b.a : ℕ) * value σ z d f)) := by
  have he := scaled_eval q b σ hz hd f
  rw [scaled, map_mul, aeval_C, map_natCast] at he
  rw [← he]
  exact q.first_reading base hd hR h

/-- Second change, with the signed odd power acting on the original
quotient over F. The whole germ at the middle endpoint is zero. -/
theorem second_eval (h : Transmits B k c D q.a r R (difference q.fixed) (b.expand f) u) :
    let v := (r - 1).factorial * response (letter d z) r (code B true r R k).K u
    (z (.inr 4) = 1 + σ θ - z (.inr 0) → v = 0) ∧
    (z (.inr 4) = 1 → v = (base.unit R d).val *
      (-((letter d z .t - algebraMap ℂ (Ambient.Space ℂ (output V) d) (σ θ)) ^ (2 * R - 1)) *
        ((q.a * b.a : ℕ) * value σ z d f))) := by
  have he := scaled_eval q b σ hz hd f
  rw [scaled, map_mul, aeval_C, map_natCast] at he
  rw [← he]
  exact q.second_reading base hd σ hz h

end
end SectionConjecture.LogBound.Coding.Components.Polynomials
