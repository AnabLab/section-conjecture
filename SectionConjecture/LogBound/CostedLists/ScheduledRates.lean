import SectionConjecture.LogBound.CostedLists.FibrePayments
import SectionConjecture.LogBound.PolynomialCopies.Shape

/-!
# Terminal entries of the rate table on the original shapes

Pojunction 155–164 and Proof-UniversalPrices §3. The scalar ramp is paid
once, separately from one pure step per coordinate. Include its stationary
summands and the displacement rate before the finite sum over moving lifts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CostedLists.PacketTable

open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {I J L Z : Type} (t : PacketTable I J L)
  (s : J → Shape) (R : J → ℕ) (shift : J → ℝ) (deg : J → ℕ)

/-- The constant part of the normalized bound in `ordinaryBudget_axis`.
The level of the ramp divides the common mesh. -/
def stationary (j : J) (M : ℝ) : ℝ :=
  7 + 8 * ((s j).R : ℝ) * (1 + M) + 2 * Fintype.card (s j).Q * (4 + (R j : ℝ))

variable [Fintype I] [Fintype J] [Fintype L]

/-- Install the coordinate counts and the charge for their common regular
fare. The remaining costs are inherited with their original exponents. -/
def scheduled : PacketTable I J (J ⊕ L) :=
  { t with
    coordinates := fun j => (s j).Q
    finiteCoordinates := fun j => (s j).finQ
    regular := fun j => 70 * (Fintype.card (s j).Q + 1 : ℝ)
    regDegree := fun _ => 0
    cost := Sum.elim (fun j => stationary s R j t.rates.mesh + shift j) t.cost
    power := Sum.elim deg t.power }

variable [Fintype Z] (C : Z → ℝ) (d : Z → ℕ) (j : J) {k H g : ℝ}
local notation "table" => withLifts (scheduled t s R shift deg) C d

/-- The coefficient is fixed even for the empty shape. No repeated
marking or choice of roots changes the terminal length. -/
theorem scheduled_regular :
    let n := (Fintype.card (s j).Q : ℝ)
    (table).rates.Covers k (n * (70 * (n + 1))) := by
  apply (table).repeated j
  change _ ≤ 70 * (Fintype.card (s j).Q + 1 : ℝ) * (1 + Real.log k) ^ (0 : ℕ)
  rw [pow_zero, mul_one]

theorem scheduled_terminal (paid : (table).rates.Paid k g) :
    let n := (Fintype.card (s j).Q : ℝ)
    n * (70 * (n + 1)) ≤ g ∧ n ≤ g ∧
    120 * t.rates.ceiling * (1 + n) ≤ k ^ 8 := by
  have h : 1 ≤ 70 * (Fintype.card (s j).Q + 1 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (s j).Q)]
  exact paid.copies h (t.scheduled_regular s R shift deg C d j)

/-- The same entry pays the zero regular slope and the actual slope
of the ramp. Only the displacement contribution needs a power of log. -/
theorem scheduled_ramp (hk : 1 ≤ k) (hH : 1 ≤ H) {v a : ℝ}
    (ha : 0 ≤ a) (hshift : a ≤ shift j * (1 + Real.log k) ^ deg j)
    (axis : (v + 1) / H ≤ stationary s R j t.rates.mesh + a) :
    (table).rates.Covers k ((v + 1) / H) ∧ (table).rates.Covers k ((0 + 1) / H) := by
  have hm := t.rates.nonneg
  have h : 1 ≤ stationary s R j t.rates.mesh := by
    unfold stationary
    have : 0 ≤ 8 * ((s j).R : ℝ) * (1 + t.rates.mesh) := by positivity
    linarith only [this, show 0 ≤ 2 * Fintype.card (s j).Q * (4 + (R j : ℝ)) by positivity]
  have hh : 1 ≤ (1 + Real.log k) ^ deg j :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hk))
  have hb : stationary s R j t.rates.mesh + a ≤
      (stationary s R j t.rates.mesh + shift j) * (1 + Real.log k) ^ deg j := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (zero_le_one.trans h) hh) hshift
  refine ⟨(table).component (some (.inl j)) (axis.trans hb),
    (table).component (some (.inl j)) (le_trans ?_ hb)⟩
  rw [zero_add]
  exact (div_le_self zero_le_one hH).trans (h.trans (le_add_of_nonneg_right ha))

end SectionConjecture.LogBound.CostedLists.PacketTable
