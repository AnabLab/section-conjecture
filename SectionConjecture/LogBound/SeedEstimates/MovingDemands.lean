import SectionConjecture.LogBound.SeedEstimates.WireRates

/-!
# Reserve the moving comparisons on a single list
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel CalibratedSides
open scoped Grid Alphabet


/-- Trchoice 371–405 and trcal 114–189. Reserve the entire table of
paired moving formats before the amplitude is chosen, including
the period-grid speed for every rank through the bound. -/
theorem moving_demands {Z : Type} [Countable Z]
    {F : Z → Type} [∀ z, Fintype (F z)]
    (n : ∀ z, F z → Type) [∀ z b, Fintype (n z b)]
    (count L M : Z → ℕ) (T : Therm) (J ε : ℝ)
    (bill : ∀ z, Budget (fun b => n z b × n z b) (count z) T.width J
      (wireAmplitude (fun b => n z b × n z b) (count z) J T) ε)
    (speed : ℕ → ℝ) (floor : Z → ℝ) :
    ∃ (rank : Z → ℕ) (depth : Z → ℝ) (π : ℕ → Demand) (index : Z → ℕ),
      Function.Injective index ∧
      (∀ z b, Fintype.card (n z b) * Fintype.card (n z b) ≤ rank z) ∧
      (∀ z, floor z ≤ depth z) ∧
      (∀ z m, m ≤ rank z → speed m + 1 ≤ depth z) ∧
      ∀ z, ((bill z).wireCost (T := T) le_rfl (L z) (depth z) (M z)).demand = π (index z) := by
  obtain ⟨index, injective⟩ := Countable.exists_injective_nat Z
  let rank (z : Z) : ℕ := ∑ b, Fintype.card (n z b) * Fintype.card (n z b)
  let depth (z : Z) : ℝ := |floor z| + ∑ m ∈ Finset.range (rank z + 1), |speed m + 1|
  let demand (z : Z) : Demand :=
    ((bill z).wireCost (T := T) le_rfl (L z) (depth z) (M z)).demand
  refine ⟨rank, depth, Function.extend index demand (fun _ => ⟨T, 0, 0, 0⟩), index, injective,
    fun z b => ?_, fun z => ?_, fun z m hm => ?_,
    fun z => (injective.extend_apply demand _ z).symm⟩
  · exact Finset.single_le_sum (f := fun b => Fintype.card (n z b) * Fintype.card (n z b))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  · exact (le_abs_self _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun m => |speed m + 1|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
      (le_add_of_nonneg_left (abs_nonneg _)))

end SectionConjecture.LogBound.SeedEstimates
