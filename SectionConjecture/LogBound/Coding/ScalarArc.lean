import SectionConjecture.LogBound.Coding.SmallColumns
import SectionConjecture.LogBound.MovingGates.ArcSubstitution

/-!
# The fixed scalar inputs along the arc

Trperiod 856–878. Use one integer for all the point monomials of
degree below R. Evaluate those same columns on the arc and retain
the positive time powers without rescaling.
-/

namespace SectionConjecture.LogBound.Coding.SmallColumns

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds PolyAction Groups
open Real Finset JointPlan.Centres MovingGates.Radial

variable {V : FI} {R : ℕ} {S : Type} {F : Type} [Field F]
  {B L : ℝ} {p : Nat.Primes}

/-- Clear every point monomial by the same integer. -/
def scale (a : ℕ) : ScalarInputs S R → ℕ
  | .inl _ => a ^ R
  | .inr _ => 1

theorem scale_pos {a : ℕ} (ha : 0 < a) (j : ScalarInputs S R) : 0 < scale a j := by
  cases j <;> simp [scale, ha]

/-- The actual first family of series, with the time variable at zero. -/
def arc (a : ℕ) (x : S → PowerSeries F) : ScalarInputs S R → PowerSeries F
  | .inl d => PowerSeries.C ((a : F) ^ R) * monoEval d.val x
  | .inr i => PowerSeries.X ^ (i.val + 1)

private theorem input_eval₂ {A : Type} [CommRing A] (base : ℤ →+* A)
    (a : ScalarInputs V.α R → ℕ) (j : ScalarInputs V.α R) (x : Option V.α → A) :
    MvPolynomial.eval₂ base x (input (V := V) a j) = (a j : A) * match j with
      | .inl m => monoEval m.val (x ∘ some)
      | .inr k => x none ^ (k.val + 1) := by
  rw [RingHom.ext_int base (algebraMap ℤ A), ← MvPolynomial.aeval_def]
  exact input_eval (V := V) a j x

/-- Substitution into the fixed polynomial used by the shared code. -/
theorem arc_eval (a : ℕ) (x : V.α → PowerSeries F) (j : ScalarInputs V.α R) :
    MvPolynomial.aeval (fun i => Option.elim i PowerSeries.X x)
      (input (V := V) (scale a) j) = arc a x j := by
  rw [MvPolynomial.aeval_def, input_eval₂ (V := V)]
  cases j <;> simp [arc, scale, Function.comp_def]

private theorem scaled_arch {f : PowerSeries qbar} (hf : Arch B L f) (c : ℕ) :
    Arch (c + B) L (PowerSeries.C (c : qbar) * f) := by
  intro v hv i
  rw [PowerSeries.coeff_C_mul, v.abv.map_mul, add_assoc, exp_add]
  apply mul_le_mul _ (hf v hv i) (v.abv.nonneg _) (exp_pos _).le
  rw [← v.norm_hom, map_natCast]
  rcases v with ⟨b, e⟩
  change b = none at hv
  subst b
  change ‖(c : ℂ)‖ ≤ _
  rw [Complex.norm_natCast]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem arc_clears [Fintype S] (φ : F →+* qbar) {a : ℕ} {w : S → ℕ}
    (hw : ∀ i, w i ≤ 1) {x : S → PowerSeries F}
    (hx : ∀ i, Clears p (w i) (PowerSeries.C (a : qbar) * PowerSeries.map φ (x i)))
    (j : ScalarInputs S R) : Clears p R (PowerSeries.map φ (arc a x j)) := by
  rcases j with d | i
  · have h : Finsupp.weight w d.val ≤ R := by
      refine le_trans ?_ d.property.2.le
      rw [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum]
      refine sum_le_sum fun i _ => ?_
      simpa using Nat.mul_le_mul_left (d.val i) (hw i)
    have he : (a : qbar) ^ R = (a : qbar) ^ (R - d.val.degree) * a ^ d.val.degree := by
      rw [← pow_add, Nat.sub_add_cancel d.property.2.le]
    rw [arc, map_mul, PowerSeries.map_C, map_pow, map_natCast, map_monoEval,
      he, map_mul, mul_assoc]
    exact ((Clears.constant ((isIntegral_natCast a).pow _)).mul (Clears.scaled hx d.val)).mono
      (by simpa using h)
  · rw [arc, map_pow, PowerSeries.map_X]
    refine Clears.mono (Clears.of_integral ?_) (Nat.zero_le _)
    intro n
    rw [PowerSeries.coeff_X_pow]
    split
    · exact isIntegral_one
    · exact isIntegral_zero

/-- The common offset also works for pure powers of the time slot. -/
theorem arc_arch [Fintype S] (φ : F →+* qbar) (a : ℕ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    {x : S → PowerSeries F} (hx : ∀ i, Arch B L (PowerSeries.map φ (x i)))
    (j : ScalarInputs S R) :
    Arch ((a : ℝ) ^ R + R * (1 + B)) (L + 1) (PowerSeries.map φ (arc a x j)) := by
  rcases j with d | i
  · rw [arc, map_mul, PowerSeries.map_C, map_pow, map_natCast, map_monoEval,
      ← Nat.cast_pow (α := qbar)]
    intro v hv n
    refine (scaled_arch (Arch.monomial hB hx d.val) (a ^ R) v hv n).trans (exp_le_exp.mpr ?_)
    push_cast
    exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr d.property.2.le) (by positivity)) _) _
  · intro v hv n
    rw [arc, map_pow, PowerSeries.map_X, PowerSeries.coeff_X_pow]
    split
    · rw [map_one]
      exact one_le_exp_iff.mpr (by positivity)
    · rw [map_zero]
      exact (exp_pos _).le

end
end SectionConjecture.LogBound.Coding.SmallColumns
