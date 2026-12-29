import SectionConjecture.LogBound.ScalarGates.PureVar
import SectionConjecture.LogBound.ScalarGates.PureMid
import SectionConjecture.LogBound.ScalarGates.PureLog

/-!
# Local time costs of pure transports

Proof-InternalSpecialization §8 and fxgrid 86–127. At the request
embedding the pure steps have zero slopes, and only transport into
the variable can contribute a pole. Count the cost of a constant
centre using the original centre, independently of its root order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarGates

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real

variable {L K : Type} [Field K] [NumberField K] {e : L → ℕ+}
  {p : Nat.Primes} {σ : K →+* completedAt (some p)} {t : L}
  {D N : ℕ} {n m C B : ℝ} {u w : GrowthBudget K e}

/-- A bound for a product of pure steps of Taylor order D. Only
steps involving the time variable count towards n. The offset
coefficient C does not include the Taylor order. -/
structure TimeCost (σ : K →+* completedAt (some p)) (t : L) (D : ℕ)
    (n C : ℝ) (w : GrowthBudget K e) : Prop where
  regular : ∀ i, i ≠ t → w.m i = 0
  slope : w.h p σ = 0
  pole : (w.m t : ℝ) ≤ e t * (n * (1 + 2 * D))
  offset : w.b p σ ≤ C * (1 + D)

namespace TimeCost

theorem merge (hu : TimeCost σ t D n C u) (hw : TimeCost σ t D m B w) :
    TimeCost σ t D (n + m) (C + B) (u.merge w) := by
  constructor
  · intro i hi
    simp only [GrowthBudget.merge_m, Pi.add_apply, hu.regular i hi, hw.regular i hi, zero_add]
  · simp only [GrowthBudget.merge_h, Pi.sup_apply, hu.slope, hw.slope, sup_idem]
  · rw [GrowthBudget.merge_m, Pi.add_apply, Int.cast_add]
    linarith only [hu.pole, hw.pole]
  · rw [GrowthBudget.merge_b, Pi.add_apply, Pi.add_apply, add_mul]
    exact add_le_add hu.offset hw.offset

omit [NumberField K] in
private theorem centre (σ : K →+* completedAt (some p)) (a : K) (N : ℕ) :
    |log ‖σ (a ^ N)‖| = N * |log ‖σ a‖| := by
  rw [map_pow, norm_pow, log_pow, abs_mul, Nat.abs_cast]

private theorem bound (D N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2 * (D : ℝ) + 1) * N * x ≤ 2 * (N * x) * (1 + D) := by
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hx]

/-- The offset of a constant step is charged to the two centres
before taking their roots. Neither centre has to be a local unit. -/
theorem constant [NeZero N] (e : L → ℕ+) (D : ℕ) (t : L)
    (a b : Kˣ) (hN : ¬p.val ∣ N) (σ : K →+* completedAt (some p)) :
    TimeCost σ t D 0 (2 * (|log ‖σ ((a : K) ^ N)‖| + |log ‖σ ((b : K) ^ N)‖|))
      (pureBudget K e N D a b) := by
  have hw : wild (some p) N = 0 := LocalEstimates.Facet.wild_coprime hN
  refine ⟨fun _ _ => rfl, rfl, by simp [pureBudget], ?_⟩
  simp only [pureBudget, pureCost, transCost, projCost, infinity, reduceCtorEq, ite_false,
    hw, zero_mul, mul_zero, add_zero, zero_add]
  rw [centre σ (a : K) N, centre σ (b : K) N, ← mul_add]
  exact bound D N (add_nonneg (abs_nonneg _) (abs_nonneg _))

variable [DecidableEq L]

/-- The middle step at a unit contributes neither a pole nor an
offset, including when the inverse gate is used. -/
theorem middle (e : L → ℕ+) (D : ℕ) (t : L) {θ ρ : K} (hN : ¬p.val ∣ N)
    (hθ : ‖σ (1 + θ)‖ = 1) (hρ : ‖σ ρ‖ = 1) :
    TimeCost σ t D 0 0 (pureMidBudget K e N D t θ ρ) := by
  obtain ⟨hb, hh⟩ := pureMidBudget_eq_zero e D t hN hθ hρ
  exact ⟨fun _ _ => rfl, hh, by simp [pureMidBudget], by rw [hb, zero_mul]⟩

/-- In a variable step the exponent in the root coordinate is
N times the shift, hence one full root order. -/
theorem variable_step (e : L → ℕ+) (D : ℕ) (t : L) (a : Kˣ) {k : ℤ} (hk : 0 ≤ k)
    (he : (N : ℤ) * k = (e t : ℤ)) (hN : ¬p.val ∣ N) (ht : ¬p.val ∣ (e t : ℕ))
    (σ : K →+* completedAt (some p)) :
    TimeCost σ t D 1 (2 * |log ‖σ ((a : K) ^ N)‖|) (pureVarBudget K e N D a t k hk) := by
  have hw : wild (some p) N = 0 := LocalEstimates.Facet.wild_coprime hN
  have hw' : wild (some p) (e t) = 0 := LocalEstimates.Facet.wild_coprime ht
  constructor
  · intro i hi
    simp [pureVarBudget, Pi.single_eq_of_ne hi]
  · simp [pureVarBudget, infinity]
  · simp only [pureVarBudget, Pi.single_eq_same, he]
    push_cast
    exact le_of_eq (by ring)
  · simp only [pureVarBudget, pureVarCost, transCost, projCost, infinity, reduceCtorEq, ite_false,
      hw, hw', zero_mul, mul_zero, add_zero, zero_add]
    rw [centre σ (a : K) N]
    exact bound D N (abs_nonneg _)

end TimeCost
end SectionConjecture.LogBound.ScalarGates
