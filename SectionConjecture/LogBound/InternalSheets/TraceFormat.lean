import SectionConjecture.LogBound.InternalSheets.RowControl

/-!
# A trace cost fixed for the finite menu

Trmark 437–479. Pay for all candidate route estimates before
the spread is known. The register format can increase during
registration, so the cost is fixed as a function of that format.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

/-- Each entry supplies a lower bound on the rate before the format charge.
A single cost function serves every entry and all possible letter counts.
The two spare registers are reserved in the same format. -/
theorem trace_format {I : Type} [Finite I] (a : I → ℝ) :
    ∃ Emax : ℝ → ℝ, ∀ (F : ℝ) (m : ℕ), (m : ℝ) + 2 ≤ F →
      ∃ (m₀ : ℕ) (rate : ℝ), m ≤ m₀ ∧ (m₀ : ℝ) + 2 ≤ F ∧
        (∀ i, a i + F ≤ rate) ∧ Emax F = rowControl F (rowRate m₀ rate) := by
  obtain ⟨A, bound⟩ := (Set.finite_range a).bddAbove
  refine ⟨fun F => rowControl F (rowRate ⌊F - 2⌋₊ (A + F)), ?_⟩
  intro F m hm
  have fits : (m : ℝ) ≤ F - 2 := le_sub_iff_add_le.mpr hm
  exact ⟨⌊F - 2⌋₊, A + F, Nat.le_floor fits,
    le_sub_iff_add_le.mp (Nat.floor_le ((Nat.cast_nonneg m).trans fits)),
    fun i => add_le_add (bound (Set.mem_range_self i)) le_rfl, rfl⟩

end SectionConjecture.LogBound.InternalSheets
