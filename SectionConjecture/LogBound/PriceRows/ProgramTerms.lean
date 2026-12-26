import SectionConjecture.LogBound.MarkedCatalogue.EntryGates
import SectionConjecture.LogBound.FiveReadings

/-!
# Counting the stacked rows of the two operands

Trchoice 351 and Proof-PrescribedRows §3. Count the equations
and output of each term, before the choice of order or strike.
The terms and their alphabets can vary with the raw cloud index.
The bound on the number of leaves is a format bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel.Pairing

/-- The operand terms determining the price at each test, and the
number of marked lifts determining the length of a request. -/
structure ProgramTerms (h d : ℕ) (A : Type) where
  delay : ℕ → ℕ
  marks : ℕ → Request h d → A → ℕ+
  pair : ℕ → ℕ → Request h d → A → Test → Σ α : Type, Term α × Term α
  limit : ℕ
  bound : ∀ n j ν y b, let p := pair n j ν y b
    p.2.1.size + p.2.2.size ≤ limit

namespace ProgramTerms

variable {h d : ℕ} {A : Type} (t : ProgramTerms h d A)
  (n j : ℕ) (ν : Request h d) (y : A) (b : Test)

/-- Count the actual stacked rows. The format bound does not enter
the registered price. -/
def rows : ℕ+ :=
  let p := t.pair n j ν y b
  ⟨Fintype.card (FullRows.Rows p.2.1 p.2.2), Fintype.card_pos⟩

theorem rows_le : (t.rows n j ν y b : ℕ) ≤ t.limit :=
  (FullRows.card_rows ..).trans (t.bound n j ν y b)

/-- Reversing the order gives exactly the same count. -/
theorem reverse :
    let p := t.pair n j ν y b
    (t.rows n j ν y b : ℕ) = Fintype.card (FullRows.Rows p.2.2 p.2.1) := by
  simp only [rows, FullRows.Rows, Fintype.card_sum, Nat.add_comm]
  rfl

theorem weight (w : ℕ) :
    let p := t.pair n j ν y b
    (((t.rows n j ν y b : ℕ) * w : ℕ) : ℝ) = Output.Family.weight p.2.1 p.2.2 w ∧
    (((t.rows n j ν y b : ℕ) * w : ℕ) : ℝ) = Output.Family.weight p.2.2 p.2.1 w := by
  dsimp only
  rw [Nat.cast_mul]
  exact ⟨rfl, by rw [t.reverse n j ν y b]; rfl⟩

end ProgramTerms
end
end SectionConjecture.LogBound.PriceRows
