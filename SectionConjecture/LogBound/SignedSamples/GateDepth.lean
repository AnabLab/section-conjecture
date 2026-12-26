import SectionConjecture.LogBound.MarkedCatalogue.EntryGates

/-!
# Issuing the row at the common perturbation depth

Trperiod 981–997, trchoice 145–148 and Lemma 22.4. The displacement
variables have depth `C_err * k` in the actual marked row. A change of
depth on axes of pole order zero preserves the pit bound of the gate block.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.GateBlock

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open scoped Classical

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n o d : ℕ} {M : ℝ}
    (g : GateBlock hk b j n o M) (axis : Fin d ↪ g.L)

private theorem pit_eq_off_axes (hzero : ∀ i, g.s.m (axis i) = 0) {S : g.L → ℝ}
    (hS : ∀ l ∉ Set.range axis, S l = g.S l) :
    g.s.pit S = g.s.pit g.S := by
  unfold GrowthBudget.pit Puiseux.depth
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ Set.range axis
  · obtain ⟨i, rfl⟩ := hl
    simp only [hzero i, Int.cast_zero, mul_zero]
  · rw [hS l hl]

/-- Use the common depth for the displacement variables of trperiod 981–997.
The row data and the bounds on the gates are used at these physical depths. -/
def withCommonDepth (K : ℝ) (hK : 0 < K) (hzero : ∀ i, g.s.m (axis i) = 0) :
    GateBlock hk b j n o M := by
  let S : g.L → ℝ := fun l => if l ∈ Set.range axis then K else g.S l
  have hS : ∀ l ∉ Set.range axis, S l = g.S l := fun l hl => ite_eq_right hl
  refine { g with S := S, depth := ?_, pit := ?_ }
  · intro l
    by_cases hl : l ∈ Set.range axis
    · simpa only [S, ite_eq_left hl] using hK
    · rw [hS l hl]
      exact g.depth l
  · rw [pit_eq_off_axes g axis hzero hS]
    exact g.pit

variable (K : ℝ) (hK : 0 < K) (hzero : ∀ i, g.s.m (axis i) = 0)

/-- Each displacement axis of the issued block has the common depth. -/
@[simp] theorem withCommonDepth_S_axis (i : Fin d) :
    (g.withCommonDepth axis K hK hzero).S (axis i) = K := by
  change (if axis i ∈ Set.range axis then K else g.S (axis i)) = K
  exact ite_eq_left ⟨i, rfl⟩

/-- The issued block keeps the original depth on every other axis. -/
theorem withCommonDepth_S_off_axis {l : g.L} (hl : l ∉ Set.range axis) :
    (g.withCommonDepth axis K hK hzero).S l = g.S l :=
  ite_eq_right hl

/-- The depth assignment preserves the actual pit charge. -/
theorem withCommonDepth_pit :
    (g.withCommonDepth axis K hK hzero).s.pit (g.withCommonDepth axis K hK hzero).S =
      g.s.pit g.S :=
  pit_eq_off_axes g axis hzero fun _ hl => g.withCommonDepth_S_off_axis axis K hK hzero hl

/-- Installing the strike carries the chosen depths to the marked row. -/
@[simp] theorem marked_withCommonDepth_S (A W : ℝ) {x : ℝ} (hx : |x| ≤ M) :
    ((g.withCommonDepth axis K hK hzero).marked A W hx).S =
      (g.withCommonDepth axis K hK hzero).S := rfl

/-- The root orders, slots, winds and shifts of the marked row are inherited from
its original gate block. -/
theorem marked_withCommonDepth_coords (A W : ℝ) {x : ℝ} (hx : |x| ≤ M) :
    let m := (g.withCommonDepth axis K hK hzero).marked A W hx
    m.e = g.e ∧ m.slot = g.slot ∧ m.wind = g.wind ∧ m.shift = g.shift :=
  ⟨rfl, rfl, rfl, rfl⟩

end
end SectionConjecture.LogBound.SignedSamples.GateBlock
