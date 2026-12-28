import SectionConjecture.LogBound.PriceChange.TerminalOffsets

/-!
# One regular price for all pure coordinate transports

Trchoice 61–104 and pojunction 155–164. There is a single charge
per coordinate, before the repeated use of the common regular
price by the schedule.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Arith

/-- The finite family indexes coordinates, even when the schedule
uses several copies of the same centres. The hypotheses concern the
unrooted values. The family may be empty. -/
theorem regular_prices {L K I : Type} [Field K] [NumberField K] [Fintype I]
    (e : L → ℕ+) (n D : ℕ) [NeZero n] (a b : I → Kˣ) {k : ℝ}
    (hk : 2 ≤ k) (hn : Real.log n ≤ k)
    (ha : ∀ i, height ((a i : K) ^ n) ≤ k) (hb : ∀ i, height ((b i : K) ^ n) ≤ k) :
    ∃ regular : GrowthBudget K e, (∀ i, constantFare e n D (a i) (b i) ≤ regular) ∧
      regular.m = 0 ∧ regular.h = 0 ∧
      regular.offset ≤ (70 * (Fintype.card I + 1 : ℝ)) * ((1 + (D : ℝ)) * k) := by
  classical
  have bounded (s : Finset I) :
      ∃ regular : GrowthBudget K e, (∀ i ∈ s, constantFare e n D (a i) (b i) ≤ regular) ∧
        regular.m = 0 ∧ regular.h = 0 ∧
        regular.offset ≤ (70 * (s.card + 1 : ℝ)) * ((1 + (D : ℝ)) * k) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, by simp, rfl, rfl, ?_⟩
      have hz : (0 : GrowthBudget K e).offset = 0 := by simp [GrowthBudget.offset]
      rw [hz]
      have hk₀ : 0 ≤ k := zero_le_two.trans hk
      positivity
    | @insert i s hi ih =>
      obtain ⟨r, cover, hm, hh, cost⟩ := ih
      let p := constantFare e n D (a i) (b i)
      obtain ⟨pm, ph⟩ := constantFare_regular e n D (a i) (b i)
      refine ⟨p.merge r, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | mem
        · exact GrowthBudget.left_le_merge _ _
        · exact (cover j mem).trans (GrowthBudget.right_le_merge _ _)
      · rw [GrowthBudget.merge_m, hm, add_zero]
        exact pm
      · rw [GrowthBudget.merge_h, hh, show p.h = 0 from ph, sup_idem]
      · have va := ha i
        have vb := hb i
        rw [height_pow] at va vb
        rw [FullRows.offset_merge, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        refine (add_le_add (constantFare_offset e n D (a i) (b i) hk hn va vb) cost).trans ?_
        exact le_of_eq (by ring)
  obtain ⟨r, cover, regular⟩ := bounded Finset.univ
  exact ⟨r, fun i => cover i (Finset.mem_univ i), regular⟩

end SectionConjecture.LogBound.PriceChange.TerminalBudget
