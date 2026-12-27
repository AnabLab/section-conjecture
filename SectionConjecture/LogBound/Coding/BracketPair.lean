import SectionConjecture.LogBound.Coding.BracketPrice

/-!
# Transmission of the two extra arc series

Pocode 85–148 and Proof-Bands §3. Fix the field, switches, jet
orders and a bound on the number of Lie factors. The two series
can vary with the level. The second one is divided before taking
the truncation. The moving denominator is independent of both.
-/

namespace SectionConjecture.LogBound.Coding.Brackets

noncomputable section

open Filter Real Scales PriceBounds Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials MovingGates.Radial Arith PeriodBounds

variable {F : Type} [Field F] [NumberField F] {V : FI} {θ : F} {p : Nat.Primes}
  {R r : ℕ} (ι : F →+* qbar) (q : Pair V p θ R) (b : Polynomials V q.β R)

/-- Read either bracket in the final identities of the two switches. -/
theorem value_eq (σ : F →ₐ[ℚ] ℂ) (z : output V → ℂ) (d : ℕ) (f : PowerSeries F) (n : ℕ) :
    value σ z d (bracket V.α f n) =
      (PowerSeries.trunc (n + 1) f).eval₂
        ((IsScalarTower.toAlgHom ℚ ℂ (Ambient.Space ℂ (output V) d)).comp σ).toRingHom
        (letter d z .t) :=
  read V.α f n _ ((Ambient.coord d z ∘ position V) ∘ point V)

private theorem offset (B : Band) {k A C : ℝ} (hk : 1 ≤ k) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    A * k ^ (B.τ₁ / 2) + C ≤ (A + C) * ramp B k := by
  have he : B.τ₁ / 2 ≤ 1 - B.lower / 2 := by
    unfold Band.τ₁ Band.lower
    linarith [code.upper_le B]
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hk he) hA)
    (le_mul_of_one_le_right hC (code.ramp_one B hk))

/-- One uniform price for all pairs of extra terms. The second payload
is the truncation of the actual quotient over F. -/
theorem transmit_pair (B : Band) (m : ℕ) (hθ : θ ≠ 0) (hr : 0 < r) (hR : r ≤ R)
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ k : ℝ in atTop,
      let n := ⌊ramp B k⌋₊
      let D := multiplier p n ^ m
      let T := A * k ^ (B.τ₁ / 2)
      0 < D ∧ p.val.Coprime D ∧ log D ≤ c * ramp B k ∧
      ∀ f g : PowerSeries F,
        Clears p m (PowerSeries.map ι f) → Arch T L (PowerSeries.map ι f) →
        Clears p m (PowerSeries.map ι g) → Arch T L (PowerSeries.map ι g) →
        (∀ v : Emb qbar, v.base ≠ none → v.abv (ι θ) < 1 →
          v.base = some p ∧ MovingGates.Radial.Jet.Vanishes (ι θ)
            (PowerSeries.map ι g) v (2 * R - 1)) →
        ∃ h : PowerSeries F, ∃ u w,
          g = (PowerSeries.X - PowerSeries.C θ) ^ (2 * R - 1) * h ∧
          Transmits B k c D q.a r R (-1) (b.expand (bracket V.α f n)) u ∧
          Transmits B k c D q.a r R (difference q.fixed) (b.expand (bracket V.α h n)) w := by
  obtain ⟨C, hC, hq⟩ := ground_quotient ι hθ (2 * R - 1)
  let a := price F m (A + C) (L + C)
  have ha : 0 ≤ a := price_nonneg (add_nonneg hA hC) (add_nonneg hL hC)
  have hac : a ≤ q.W + b.cost 1 a :=
    (b.cost_le 1).trans (le_add_of_nonneg_left q.nonneg)
  refine ⟨_, ha.trans hac, ?_⟩
  filter_upwards [eventually_ge_atTop 1, transmit_extra B q b hr hR ha] with k hk hu
  intro n D T
  have ht := code.ramp_one B hk
  have hm : 7 * m ≤ a := by
    unfold a price
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (F →ₐ[ℚ] ℂ))]
  have hn : (n : ℝ) ≤ ramp B k := Nat.floor_le (zero_le_one.trans ht)
  refine ⟨pow_pos (multiplier_pos ..) _, coprime_multiplier .., ?_, ?_⟩
  · refine (log_multiplier p n m).trans ?_
    rw [← mul_assoc, mul_comm (m : ℝ)]
    exact mul_le_mul (hm.trans hac) hn (Nat.cast_nonneg _) (ha.trans hac)
  intro f g df af dg ag hj
  obtain ⟨h, he, dh, ah⟩ := hq hL dg ag hj
  have af' : Arch (T + C) (L + C) (PowerSeries.map ι f) := by
    intro v hv i
    exact (af v hv i).trans (exp_le_exp.mpr (add_le_add (le_add_of_nonneg_right hC)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (Nat.cast_nonneg _))))
  have ht' := offset B hk hA hC
  obtain ⟨hD, _, hf, hdf, hlf, hnf⟩ :=
    priced ι V.α ht (add_nonneg hA hC) ht' (add_nonneg hL hC) df af'
  obtain ⟨_, _, hh, hdh, hlh, hnh⟩ :=
    priced ι V.α ht (add_nonneg hA hC) ht' (add_nonneg hL hC) dh ah
  obtain ⟨u, h₁⟩ := hu (-1) (by simp) hD hf hdf hlf hnf
  obtain ⟨w, h₂⟩ := hu (difference q.fixed) (by simp) hD hh hdh hlh hnh
  exact ⟨h, u, w, he, h₁, h₂⟩

end
end SectionConjecture.LogBound.Coding.Brackets
