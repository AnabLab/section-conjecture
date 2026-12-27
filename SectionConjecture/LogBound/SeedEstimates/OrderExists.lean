import SectionConjecture.LogBound.SeedEstimates.ExcursionOrder

/-!
# A common tour for all excursion columns

Trmark 164–182. The lengths of the subdivided paths determine one
order of the stops before any markings are chosen.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

-- On a partial set of columns we only ask to visit each tip.
-- Use natural indices to concatenate walks at their common origin.
private theorem excursion_walk {I : Type} (d : I → ℕ) (pos : ∀ i, 0 < d i)
    (s : Finset I) :
    ∃ p : ℕ → StopIndex d, p 0 = none ∧ p (2 * ∑ i ∈ s, d i) = none ∧
      (∀ i ∈ s, ∃ j < 2 * ∑ a ∈ s, d a, p (j + 1) = stopIndex d i (Fin.last (d i))) ∧
      ∀ j < 2 * ∑ i ∈ s, d i, ∃ (i : I) (k : Fin (d i)),
        (p j = stopIndex d i k.castSucc ∧ p (j + 1) = stopIndex d i k.succ) ∨
        (p j = stopIndex d i k.succ ∧ p (j + 1) = stopIndex d i k.castSucc) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => none, rfl, rfl, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q, start, finish, tips, legs⟩ := ih
    rw [Finset.sum_insert hi, mul_add]
    -- The new excursion has height j on the way out and 2 * d i - j on return.
    let height (j : ℕ) : Fin (d i + 1) := ⟨min j (2 * d i - j), by omega⟩
    let p (j : ℕ) := if j ≤ 2 * d i then stopIndex d i (height j) else q (j - 2 * d i)
    have head (j : ℕ) (hj : j ≤ 2 * d i) : p j = stopIndex d i (height j) := ite_eq_left hj
    have tail (j : ℕ) : p (2 * d i + j) = q j := by
      cases j with
      | zero =>
        rw [add_zero, head _ le_rfl, show height (2 * d i) = 0 by ext; simp [height], start]
        rfl
      | succ j => simp [p]
    refine ⟨p, ?_, (tail _).trans finish, ?_, ?_⟩
    · rw [head _ (Nat.zero_le _), show height 0 = 0 by ext; simp [height]]
      rfl
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · have h := pos a
        refine ⟨d a - 1, by omega, ?_⟩
        rw [Nat.sub_add_cancel h, head _ (by omega)]
        apply congrArg (stopIndex d a)
        ext
        simp only [height, Fin.val_last]
        omega
      · obtain ⟨j, hj, e⟩ := tips a ha
        exact ⟨2 * d i + j, Nat.add_lt_add_left hj _, by rw [add_assoc, tail, e]⟩
    · intro j hj
      by_cases h : j < 2 * d i
      · rw [head _ h.le, head _ h]
        by_cases out : j < d i
        case' pos => refine ⟨i, ⟨j, out⟩, .inl ⟨?_, ?_⟩⟩
        case' neg => refine ⟨i, ⟨2 * d i - j - 1, by omega⟩, .inr ⟨?_, ?_⟩⟩
        all_goals
          apply congrArg (stopIndex d i)
          apply Fin.ext
          simp [height]
          omega
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
        rw [tail, add_assoc, tail]
        exact legs j (by omega)

/-- Concatenate one outward and return walk for each column.
All walks share a single initial vertex. -/
theorem ExcursionOrder.exists_order {I : Type} [Fintype I] [Nonempty I]
    (d : I → ℕ) (pos : ∀ i, 0 < d i) :
    Nonempty (ExcursionOrder d (2 * ∑ i, d i)) := by
  obtain ⟨p, start, finish, hits, legs⟩ := excursion_walk d pos Finset.univ
  choose j hj tip using fun i => hits i (Finset.mem_univ i)
  let f : I → Fin (2 * ∑ i, d i) := fun i => ⟨j i, hj i⟩
  -- A tip records its column because the outward walk has positive length.
  have label (i) : stopIndex d i (Fin.last (d i)) =
      some ⟨i, ⟨d i - 1, Nat.sub_lt (pos i) Nat.zero_lt_one⟩⟩ := by
    rw [show Fin.last (d i) = (⟨d i - 1, Nat.sub_lt (pos i) Nat.zero_lt_one⟩ : Fin (d i)).succ
      from Fin.ext (Nat.sub_add_cancel (pos i)).symm]
    rfl
  have inj : Function.Injective f := by
    intro a b h
    have e : j a = j b := congrArg Fin.val h
    have t := tip b
    rw [← e, tip a, label a, label b] at t
    exact congrArg Sigma.fst (Option.some.inj t)
  have hd : 0 < ∑ i, d i := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty
  exact ⟨⟨fun k => p k.val, ⟨f, inj⟩, by omega, start, finish, tip,
    fun k => legs k.val k.isLt⟩⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
