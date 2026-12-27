import SectionConjecture.LogBound.PriceChange.WirePit

/-!
# A common price for the physical banks

Trchoice 6–9 and trwindow 209–221. After embedding the variables of
each marking into the bank, take a supremum over the moving budgets
and a separate supremum over the scalar budgets. Each family shares
one pole coordinate. The two coordinates may coincide. Merging the
suprema with the terminal budget pays once for each contribution.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux

variable {K : Type} [Field K] [NumberField K]

namespace PriceChange.GroupBudget

variable {I J L : Type} {e : J → ℕ+} {d : L → ℕ+}

/-- A renaming into the bank preserves single-coordinate pole support
when the old pole axis is sent to the chosen bank axis. -/
theorem rename_one_axis (s : GrowthBudget K d) (ψ : L ↪ J) (e : J → ℕ+)
    {x : L} {z : J} (hx : ψ x = z) (h : ∀ y, y ≠ x → s.m y = 0) :
    ∀ y, y ≠ z → (s.rename ψ e).m y = 0 := by
  intro y hy
  rw [GrowthBudget.rename_m]
  by_cases hmem : y ∈ Set.range ψ
  · obtain ⟨i, rfl⟩ := hmem
    rw [pad_apply]
    exact h i fun hi => hy ((congrArg ψ hi).trans hx)
  · exact pad_off _ _ hmem

/-- Apply a local charge estimate directly on the bank when depths
and root orders agree along its embedding. -/
theorem pit_rename [Fintype L] [Fintype J] (s : GrowthBudget K d) (ψ : L ↪ J)
    {S : J → ℝ} {T : L → ℝ} (he : e ∘ ψ = d) (hS : S ∘ ψ = T) :
    (s.rename ψ e).pit S = s.pit T := by
  rw [GrowthBudget.pit, GrowthBudget.rename_m, depth_pad, he, hS]
  rfl

theorem sup_one_axis (s : I → GrowthBudget K e) (x : J)
    (h : ∀ i y, y ≠ x → (s i).m y = 0) (t : Finset I) :
    ∀ y, y ≠ x → (t.sup s).m y = 0 := by
  classical
  intro y hy
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t _ ih => simp [h i y hy, ih]

variable [Fintype I] (u v : I → GrowthBudget K e) (w : GrowthBudget K e)

/-- The same price pays the moving pair and the two terminal actions
of every marking and every window. -/
def price : GrowthBudget K e :=
  (Finset.univ.sup u).merge ((Finset.univ.sup v).merge w)

theorem merge_le (i : I) : (u i).merge (v i) ≤ price u v w :=
  GrowthBudget.merge_mono (Finset.le_sup (f := u) (Finset.mem_univ i))
    ((Finset.le_sup (f := v) (Finset.mem_univ i)).trans (GrowthBudget.left_le_merge _ w))

theorem last_le : w ≤ price u v w :=
  (GrowthBudget.right_le_merge _ w).trans (GrowthBudget.right_le_merge _ _)

variable [Fintype J] {S : J → ℝ} {k C D E : ℝ} {b l : ℕ} (j₀ j₁ : J)
    (hu : ∀ i y, y ≠ j₀ → (u i).m y = 0)
    (hv : ∀ i y, y ≠ j₁ → (v i).m y = 0)
    (hp : ∀ i, tick b * (5 * (u i).pit S) ≤ signal k l * C)
    (hq : ∀ i, tick b * (5 * (v i).pit S) ≤ signal k l * D)
    (hw : tick b * (5 * w.pit S) ≤ signal k l * E)

include hu hv hp hq hw

/-- For an empty family the two suprema vanish, so the caps must
also bound zero. For arbitrary families each supremum costs at most
its own cap, even if the maxima occur at different markings. -/
theorem pit_of_nonneg (hC : 0 ≤ signal k l * C) (hD : 0 ≤ signal k l * D) :
    tick b * (5 * (price u v w).pit S) ≤ signal k l * (C + D + E) := by
  have h₁ := SeedEstimates.ArchSlice.pit_sup_one_axis u j₀ hu (S := S)
    (a := tick b * 5) hC (fun i => (mul_assoc _ _ _).trans_le (hp i)) Finset.univ
  have h₂ := SeedEstimates.ArchSlice.pit_sup_one_axis v j₁ hv (S := S)
    (a := tick b * 5) hD (fun i => (mul_assoc _ _ _).trans_le (hq i)) Finset.univ
  rw [price, GrowthBudget.pit_merge, GrowthBudget.pit_merge, ← mul_assoc,
    mul_add, mul_add (tick b * 5), mul_assoc _ _ (w.pit S),
    add_assoc C D E, mul_add (signal k l), mul_add (signal k l)]
  exact add_le_add h₁ (add_le_add h₂ hw)

/-- The pole bound of `physical_fits` on a nonempty group. Positive
depths make both caps nonnegative already at a single marking. -/
theorem pit [Nonempty I] (hS : ∀ j, 0 < S j) :
    tick b * (5 * (price u v w).pit S) ≤ signal k l * (C + D + E) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hn (s : GrowthBudget K e) : 0 ≤ tick b * (5 * s.pit S) :=
    mul_nonneg (tick_pos b).le (mul_nonneg (by norm_num)
      (depth_nonneg _ (fun j => (hS j).le) s.m_nonneg))
  exact pit_of_nonneg u v w j₀ j₁ hu hv hp hq hw
    ((hn _).trans (hp i)) ((hn _).trans (hq i))

end PriceChange.GroupBudget

namespace SeedEstimates.ArchSlice.Moving

open HodgeBounds PriceChange.GroupBudget

/-- The common moving budget has no poles away from the shared cusp,
including after accounting for all factors in the pile. -/
theorem commonBudget_one_axis {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k T ε : ℝ} (v : Moving ι k T ε) (s : ∀ j, GrowthBudget K (v.r j).e) (d : Pile)
    (h : ∀ j y, y ≠ (v.r j).axis false → (s j).m y = 0) :
    ∀ y, y ≠ .inl false → (v.commonBudget s d).m y = 0 := by
  intro y hy
  have h₀ := sup_one_axis (v.renamedBudget s) (.inl false)
    (fun j => rename_one_axis (s j) (v.wireEmbedding j) v.commonOrders
      (v.wireEmbedding_axis j false) (h j)) Finset.univ y hy
  rw [commonBudget, GrowthBudget.dilate_m, h₀, mul_zero]

end SeedEstimates.ArchSlice.Moving

end
end SectionConjecture.LogBound
