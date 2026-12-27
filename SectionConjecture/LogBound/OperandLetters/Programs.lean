import SectionConjecture.LogBound.OperandLetters.Five
import SectionConjecture.LogBound.MarkedCatalogue.PricedRows

/-!
# Issue both terms of each marked test at its actual signal

Trchoice 351–360 and Proof-PrescribedRows §§3–4. Use the prescribed
terms before deciding which to strike. The number of windows and
the final actions have no effect on the issued terms.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel
open PlacementMean FullRows

open PeriodBounds PriceRows

variable {h d : ℕ} {A : Type} {k : ℝ}

/-- Data fixed before a raw mesh choice. The designs can vary across
the raw indices, but the bound for their term sizes is uniform. -/
structure Instructions (h d : ℕ) (A : Type) where
  delay : ℕ → ℕ
  marks : ℕ → Request h d → A → ℕ+
  five : ℕ → ℕ → Request h d → A → Five
  limit : ℕ
  bound : ∀ b j ν y t, ((five b j ν y).reading t).pair.letters ≤ limit

namespace Instructions

variable (T : Instructions h d A)

/-- The design used at the given physical indices and reading. -/
abbrev design (b j : ℕ) (ν : Request h d) (y : A) (t : Test) :=
  (T.five b j ν y).reading t

/-- Compile the two marked trees with one signal and one budget.
The order here is the original order even at V. The selection of
an ordered entry and the sign of the final reading are separate. -/
def terms (hk : 1 < k) : ProgramTerms h d A where
  delay := T.delay
  marks := T.marks
  pair b j ν y t :=
    let D := T.design b j ν y t
    ⟨D.α, D.pair.term (signal k j) false, D.pair.term (signal k j) true⟩
  limit := T.limit
  bound b j ν y t :=
    let B := (T.design b j ν y t).pair
    (B.row_format.choose_spec _ (signal_pos hk j) false).1.le.trans (T.bound b j ν y t)

variable (hk : 1 < k) (b j : ℕ) (ν : Request h d) (y : A) (t : Test)

@[simp]
theorem terms_delay : (T.terms hk).delay j = T.delay j := rfl

@[simp]
theorem terms_marks : (T.terms hk).marks j ν y = T.marks j ν y := rfl

@[simp]
theorem terms_limit : (T.terms hk).limit = T.limit := rfl

/-- Dependent equality of the alphabet and both terms, including
all shifts, at the original request and alternative. -/
theorem terms_pair :
    let D := T.design b j ν y t
    (T.terms hk).pair b j ν y t =
      ⟨D.α, D.pair.term (signal k j) false, D.pair.term (signal k j) true⟩ := rfl

/-- Exact row count for the pricing interface. -/
theorem rows :
    (T.design b j ν y t).pair.rowCount = ((T.terms hk).rows b j ν y t : ℕ) :=
  ((T.design b j ν y t).pair.program (T.terms hk) b j ν y t
    (signal_pos hk j) false (T.terms_pair hk b j ν y t)).2

/-- The same count applies to the actual ordered pair in either direction. -/
theorem ordered (dir : Bool) :
    let B := (T.design b j ν y t).pair
    Fintype.card (Rows (B.term (signal k j) dir) (B.term (signal k j) (!dir))) =
      ((T.terms hk).rows b j ν y t : ℕ) :=
  ((T.design b j ν y t).pair.row_format.choose_spec _ (signal_pos hk j) dir).2.1.trans
    (T.rows hk b j ν y t)

end Instructions

end
end SectionConjecture.LogBound.OperandLetters
