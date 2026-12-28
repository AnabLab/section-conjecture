import SectionConjecture.LogBound.JointPlan.Centres.TablePlayback

/-!
# Choose the matrix exponent before the marking

The choice of anchor or the map selecting point coordinates may depend on
a later marking. There are only finitely many possibilities on the fixed
register. The norm allowance is at least two, so increasing the exponent
preserves every comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows
open scoped Alphabet

theorem ColumnLimit.mono {z : RegisterMatch.Parameters} {I : Type} [Fintype I] [DecidableEq I]
    {N M : ℕ} (bound : ColumnLimit z I N) (le : N ≤ M) : ColumnLimit z I M := by
  unfold ColumnLimit at bound ⊢
  dsimp only at bound ⊢
  intro H hH δ hδ v hv F G near i j
  exact (bound H hH hδ hv near i j).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ H) le) hδ)

/-- One exponent works on every later choice of selector and distinguished row. -/
theorem uniform_column_limit (V T W : FI) (h d : ℕ) {R : ℕ} (hR : 1 < R) :
    ∃ N : ℕ, ∀ (sel : Fin h → V.α) (a : Fin h),
      ColumnLimit (FactorialColumns.parameters V T W hR sel a) (Request h d) N := by
  classical
  choose n bound using fun z : (Fin h → V.α) × Fin h =>
    factorial_column_limit V T W d hR z.1 z.2
  obtain ⟨N, le⟩ := (Set.finite_range n).bddAbove
  exact ⟨N, fun sel a => (bound (sel, a)).mono (le (Set.mem_range_self (sel, a)))⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
