import SectionConjecture.LogBound.TaylorHeight.Transfer

/-!
# Taylor coefficients with a common offset at every order

The last assertion of Proposition C.3 (`prop:height`). Index by
the new power after taking the Taylor coefficient, so the same
offset works through every order up to D.
-/

namespace SectionConjecture.LogBound.TaylorHeight

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places
open Real (exp log)

variable {n e i D : ℕ} {m : ℝ} {A B : Cost}

/-- Include all ordinary Taylor indices and the signed numerator
of the power of the punctured coordinate. -/
abbrev Coefficients (n : ℕ) := (Fin n → ℕ) → ℤ → ℂ

/-- Ordinary total order. -/
def order (I : Fin n → ℕ) : ℝ := ((∑ d, I d : ℕ) : ℝ)

/-- The exponent in the coefficient bound of `eq:slopes`. -/
def bill (e : ℕ) (A B : Cost) (I : Fin n → ℕ) (j : ℤ) (v : Place) : ℝ :=
  B.val v + A.val v * (order I + max 0 (power e j))

/-- A common pole bound and local bounds for one marked series.
The same A, B and m can be used for an entire family. -/
structure Bounded (e : ℕ) (m : ℝ) (A B : Cost) (c : Coefficients n) : Prop where
  pole : ∀ I j, c I j ≠ 0 → -m ≤ power e j
  estimate : ∀ I j v, v.abv (c I j) ≤ exp (bill e A B I j v)

/-- Coefficient of the Taylor increment to order i, indexed by the
new exponent j/e. The binomial is taken at the old exponent. -/
def taylor (e i : ℕ) (c : Coefficients n) : Coefficients n :=
  fun I j => binomial e (prior e i j) i * c I (prior e i j)

variable {c : Coefficients n}

/-- Logarithmic form of the coefficient bound, also for zero entries. -/
theorem Bounded.log_le (h : Bounded e m A B c) (I : Fin n → ℕ) (j : ℤ) (v : Place) :
    max (v.log (c I j)) 0 ≤ bill e A B I j v :=
  v.max_log_le (add_nonneg (B.nonneg v) (mul_nonneg (A.nonneg v)
    (add_nonneg (Nat.cast_nonneg _) (le_max_left _ _)))) (h.estimate I j v)

variable [NeZero e]

/-- Propagate both bounds with no dependence on the particular
series, marking or chosen order through D. -/
theorem Bounded.taylor (h : Bounded e m A B c) (hm : 0 ≤ m) (hi : i ≤ D) :
    Bounded e (m + D) A.slope (A.offset B e D hm) (taylor e i c) := by
  constructor
  · intro I j hn
    have hp := h.pole I (prior e i j) (right_ne_zero_of_mul hn)
    rw [power_prior] at hp
    linarith [show (i : ℝ) ≤ D from Nat.cast_le.mpr hi]
  · intro I j v
    by_cases hz : c I (prior e i j) = 0
    · rw [TaylorHeight.taylor, hz, mul_zero, map_zero]
      exact Real.exp_nonneg _
    have hp := h.pole I _ hz
    have h₁ := v.mul_le (binomial_le e (prior e i j) i v) (h.estimate I (prior e i j) v)
    unfold bill at h₁
    rw [power_prior] at hp h₁
    exact h₁.trans (Real.exp_le_exp.mpr
      (charge A B e v hm hi (t := order I) (Nat.cast_nonneg _) hp))

end
end SectionConjecture.LogBound.TaylorHeight
