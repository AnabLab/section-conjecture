import SectionConjecture.LogBound.InitialMotions.InitialPiece
import SectionConjecture.LogBound.PriceChange.TerminalOffsets
import SectionConjecture.LogBound.OperandCosts.TerminalSlopes

/-!
# The ordinary prefix has two kinds of step prices

Trchoice 61–88 and trwindow 316–335. A displaced coordinate uses
the wire slopes and the height of its original endpoint. Only a
power of a slot pays a pole, at its own axis.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions.Source

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open ScalarGates FullRows PriceChange.TerminalBudget OperandCosts

variable {L K : Type} [DecidableEq L] [Field K] [NumberField K]
    (e : L → ℕ+) (D : ℕ)
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {R : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (R j))

/-- The offset coincides with the midpoint estimate because both
diagonal charges and the relative action have the same offsets. -/
theorem shifted_fare (t : L) (n : ℕ) [NeZero n] {x : K} (hx : x ≠ 0)
    (f : Puiseux L K) {κ : ℝ} (hk : 2 ≤ κ) (hn : Real.log n ≤ κ)
    (hp : height (x ^ n) ≤ κ) :
    let b := (shifted x hx f).fare e D hρ n
    b.m = 0 ∧ b.h = ρ ∧ b.offset ≤ 70 * ((1 + (D : ℝ)) * κ) := by
  intro b
  refine ⟨midpoint_m e n D t 0 x, ?_, midpoint_offset e n D t 0 x hk hn hp⟩
  change ρ ⊔ (ρ ⊔ 0) = ρ
  have h : 0 ≤ ρ := fun v σ j => (hρ j).nonneg v σ
  rw [sup_eq_left.mpr h, sup_idem]

/-- At a slot the exponent is exactly the depth divided by the
root order, as in the marked ramp. -/
theorem slot_fare (n : ℕ) (t : L) (j : ℕ) (he : n * j = (e t : ℕ))
    {κ : ℝ} (hk : 2 ≤ κ) (ht : Real.log (e t : ℕ) ≤ κ) :
    let b := (slot t j).fare e D hρ n
    b.m = Pi.single t ((1 + 3 * (D : ℤ)) * (e t : ℤ)) ∧
      (∀ l, b.slope l ≤ (Pi.single t 1 : L → ℝ) l) ∧
      b.offset ≤ 70 * ((1 + (D : ℝ)) * κ) := by
  intro b
  refine ⟨variableFare_m e D (1 : Kˣ) t he, ?_, ?_⟩
  · intro l
    change (variableFare e n D (1 : Kˣ) t j).slope l ≤ _
    rw [GrowthBudget.slope, variableFare_h]
    exact pureVarBudget_slope_le e n D (1 : Kˣ) t j (Int.natCast_nonneg j) l
  · have ho : height (((1 : Kˣ) : K) ^ n) ≤ κ := by
      simpa using (show (0 : ℝ) ≤ κ by linarith only [hk])
    refine le_trans ?_ (variableFare_offset e D (1 : Kˣ) t he hk ht ho)
    unfold b fare variableFare
    rw [price_offset, price_offset]
    have hz : (0 : GrowthBudget K e).offset = 0 := by simp [GrowthBudget.offset]
    rw [hz]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (GrowthBudget.offset_nonneg _) le_rfl) (by positivity))) le_rfl

end
end SectionConjecture.LogBound.InitialMotions.Source
