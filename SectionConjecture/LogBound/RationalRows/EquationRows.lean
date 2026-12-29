import SectionConjecture.LogBound.RationalRows.RowsOver
import SectionConjecture.LogBound.Coding.GroundArc

/-!
# The equation series at a division level

Trperiod 886–935 and trrank 45–83. Account for a single fixed
denominator from the arc by increasing the shared integer in the
list bound. This keeps the coefficient field and all weights.
-/

namespace SectionConjecture.LogBound.RationalRows.Bound

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds
open MvPolynomial Real Complexity MovingGates.Radial Coding

variable {k S J : Type} [Field k] [CharZero k]
  {w : S → ℕ} {e : ℕ} {f : ℕ → J → MvPolynomial S k}
  (b : Bound w e f) {a : ℕ}

/-- Use the same multiplier for every coefficient in the list of constants. -/
def scaled (ha : 0 < a) : Bound w e f :=
  { b with ground := { b.ground with
      den := a * b.ground.den
      pos := Nat.mul_pos ha b.ground.pos
      integral := fun x hx => by
        rw [Nat.cast_mul, mul_assoc]
        exact (isIntegral_natCast a).mul (b.ground.integral x hx) } }

/-- The enlarged common clearing makes precisely the required change. -/
theorem scaled_rows (ha : 0 < a) (r R : ℕ) (j) :
    (b.scaled ha).rows r R j = C ((a : k) ^ b.order r R) * b.rows r R j := by
  change C (((a * b.ground.den : ℕ) : k) ^ b.order r R) * _ = _
  rw [Nat.cast_mul, mul_pow, map_mul, mul_assoc]
  rfl

variable [Fintype S] [Algebra.IsAlgebraic ℚ k] {F : Type} [Field F] [NumberField F]
  (ι : F →+* k) (τ : F →+* qbar) {p : Nat.Primes} {B L : ℝ}

/-- The same complex cost and denominator exponent work for all
equations, division levels and arcs with the specified bounds. -/
theorem evaluate_rows_over (ha : 0 < a) (hι : RowsOver ι f)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r R : ℕ) (j) (x : S → PowerSeries F),
      (∀ i, Clears p (w i) (PowerSeries.C (a : qbar) * PowerSeries.map τ (x i))) →
      (∀ i, Arch B L (PowerSeries.map τ (x i))) →
      ∃ g : MvPolynomial S F, map ι g = (b.scaled ha).rows r R j ∧
        Clears p (R + b.size) (PowerSeries.map τ (eval₂ PowerSeries.C x g)) ∧
        Arch (b.order r R * C) (L + 1) (PowerSeries.map τ (eval₂ PowerSeries.C x g)) := by
  obtain ⟨C, hC, hm⟩ := (b.scaled ha).archimedean
  refine ⟨C + (1 + B), by positivity, ?_⟩
  intro r R j x hx h
  rw [scaled_rows, mul_add]
  obtain ⟨hd, hw⟩ := b.degrees r R j
  refine GroundRows.evaluate ι τ a hB (fun d => ?_) hd hw ?_ hx h
  · exact ⟨hι.coeff b r R j d, (b.coefficients r R j d).2⟩
  · rw [← scaled_rows b ha]
    exact hm r R j

/-- Specialization when all constants in the given bound lie in the chosen field. -/
theorem evaluate_rows (ha : 0 < a) (hι : (b.ground.field : Set k) ⊆ Set.range ι)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r R : ℕ) (j) (x : S → PowerSeries F),
      (∀ i, Clears p (w i) (PowerSeries.C (a : qbar) * PowerSeries.map τ (x i))) →
      (∀ i, Arch B L (PowerSeries.map τ (x i))) →
      ∃ g : MvPolynomial S F, map ι g = (b.scaled ha).rows r R j ∧
        Clears p (R + b.size) (PowerSeries.map τ (eval₂ PowerSeries.C x g)) ∧
        Arch (b.order r R * C) (L + 1) (PowerSeries.map τ (eval₂ PowerSeries.C x g)) :=
  evaluate_rows_over b ι τ ha (RowsOver.of_bound b hι) hB

end
end SectionConjecture.LogBound.RationalRows.Bound
