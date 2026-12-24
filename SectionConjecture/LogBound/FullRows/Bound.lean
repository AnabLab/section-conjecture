import SectionConjecture.LogBound.FullRows.Budget
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.TestBound
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate

/-!
# The [S] format of the full row test

`lem:compile5` and trchoice.tex §23.1, item 4: the test of the reduced full row (22.3)
satisfies openai/math's `Test.TestBound` at a level `d` with size `N`. The coefficient part is
`row_full`; its budget has `pit` equal to `2 · pit t + 5 · pit s`. The remaining conditions
are the sizes, radii and scores of the row. They are hypotheses here, fixed by the choice of
parameters in the assembly (#1312).
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot Matrix
open scoped Classical

variable {M : PortLayout} {L K α : Type} [Field K] [NumberField K] [Fintype L]
  {e : L → ℕ+} {u v : Term α}

/-- The budget of the blocks of the full row (`row_full`). -/
abbrev rowBudget (u v : Term α) (s t : GrowthBudget K e) : GrowthBudget K e :=
  ((t.dilate 2).merge (s.dilate 5)).puff (2 * Real.log (Fintype.card (Rows u v)))

/-- The `pit` of the row budget. -/
theorem pit_rowBudget (s t : GrowthBudget K e) (S : L → ℝ) :
    (rowBudget u v s t).pit S = 2 * t.pit S + 5 * s.pit S := by
  simp [rowBudget]

/-- **The full row test in the [S] format.** Given the hypotheses of `row_full` on the gates,
and the size, radius and score conditions at the level `d` with size `N`, the test of the full
row (22.3) satisfies `TestBound` for the row budget, for both signs. -/
theorem row_testBound (d : Level) (N : ℝ) {S : L → ℝ} (s t : GrowthBudget K e)
    (gate : α → (Block M L K)ˣ) (L₁ L₂ : (Block M L K)ˣ) (qProj fill₁ fill₂ : Block M L K)
    (ε : Bool) {Y : Finset ℝ} (hY : Y.Nonempty) (score : Cols u v ⊕ Fills → ℝ)
    (hgate : ∀ a, s.Carries (gate a)) (hL₁ : s.Carries L₁) (hL₂ : s.Carries L₂)
    (hq : s.Full qProj) (hf₁ : s.Full fill₁) (hf₂ : s.Full fill₂)
    (ht : ∀ x ∈ ratEntries u v, ∀ w (σ : K →+* Arith.completedAt w),
      ‖σ (algebraMap ℚ K x)‖ ≤ Real.exp (t.b w σ))
    (hN : 1 ≤ N) (hcols : (Fintype.card (Cols u v) : ℝ) + 2 ≤ N) (hflags : (Y.card : ℝ) ≤ N)
    (hrad : M.rad ≤ (d.lam * d.k) * N) (hflag_rad : ∀ y ∈ Y, |y| ≤ (d.lam * d.k) * N)
    (hdim : d.lam ^ 2 * Real.log (Fintype.card M.port) ≤ (d.R / d.k) ^ 2 * N)
    (hscores : ∀ c, |score c| ≤ d.R * N) (hS : ∀ j, 0 < S j)
    (hpit : d.lam * (2 * t.pit S + 5 * s.pit S) ≤ d.R * N) :
    (row u v gate L₁ L₂ qProj fill₁ fill₂ ε hY score).TestBound d N S (rowBudget u v s t) where
  one := hN
  cols := by
    rw [Fintype.card_sum, Fintype.card_bool, Nat.cast_add, Nat.cast_ofNat]
    exact hcols
  flags := hflags
  rad := hrad
  flag_rad := hflag_rad
  dim := hdim
  scores := hscores
  depth := hS
  pit := by rw [pit_rowBudget]; exact hpit
  full i c := row_full s t gate L₁ L₂ qProj fill₁ fill₂ ε hY score hgate hL₁ hL₂ hq hf₁ hf₂ ht i c

end

end SectionConjecture.LogBound.FullRows
