import SectionConjecture.LogBound.OperandLetters.Programs

/-!
# Uniform format and start of the finite list of prescriptions

Proof-PrescribedRows §§1, 3–4, 8. Bound the program size before
the raw indices. At each replica wait for the whole finite list
of prescribed rows to be available.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel
open PlacementMean FullRows

open PeriodBounds PriceRows

variable {h d : ℕ} {A : Type} {k : ℝ}

open Filter

variable [Fintype A]

/-- A finite choice of the two input trees at each request and
alternative. A single ordering of the lifts serves all readings. -/
structure Prescriptions (h d : ℕ) (A : Type) where
  five : Request h d → A → Five
  lifts : ℕ+
  copies : ℕ → Request h d → A → ℕ+

namespace Prescriptions

variable (P : Prescriptions h d A)

/-- The size bound concerns terms, before counting windows or markings. -/
def limit : ℕ :=
  Finset.univ.sup (fun z : Request h d × A × Test =>
    ((P.five z.1 z.2.1).reading z.2.2).pair.letters)

theorem letters_le (ν : Request h d) (y : A) (t : Test) :
    ((P.five ν y).reading t).pair.letters ≤ P.limit :=
  Finset.le_sup (f := fun z : Request h d × A × Test =>
    ((P.five z.1 z.2.1).reading z.2.2).pair.letters) (Finset.mem_univ (ν, y, t))

/-- One upper bound on the shifts and fills before increasing the
length of any list. No summation over markings enters this bound. -/
theorem score_bound :
    ∃ H : ℝ, ∀ ν y t, ((P.five ν y).reading t).pair.scoreBound ≤ H := by
  let f := fun z : Request h d × A × Test =>
    ((P.five z.1 z.2.1).reading z.2.2).pair.scoreBound
  obtain ⟨H, hH⟩ := (Set.finite_range f).bddAbove
  exact ⟨H, fun ν y t => hH (Set.mem_range_self (ν, y, t))⟩

/-- Take one maximum of the raw starting indices for the finitely
many entries at the given replica. -/
theorem simultaneous (ready : ℕ → ℕ → Request h d → A → Test → Prop)
    (eventual : ∀ j ν y t, ∀ᶠ b in atTop, ready b j ν y t) :
    ∃ delay : ℕ → ℕ, ∀ j b, delay j ≤ b → ∀ ν y t, ready b j ν y t := by
  have he (j : ℕ) : ∀ᶠ b in atTop, ∀ ν y t, ready b j ν y t :=
    eventually_all.mpr fun ν => eventually_all.mpr fun y =>
      eventually_all.mpr (eventual j ν y)
  choose delay hd using fun j => eventually_atTop.1 (he j)
  exact ⟨delay, hd⟩

/-- Install the positive number of marked lifts, before the calendar
multiplies by the number of windows. -/
def instructions (delay : ℕ → ℕ) : Instructions h d A where
  delay := delay
  marks j ν y := P.lifts * P.copies j ν y
  five _ _ := P.five
  limit := P.limit
  bound _ _ := P.letters_le

variable (delay : ℕ → ℕ) (hk : 1 < k) (b j : ℕ) (ν : Request h d) (y : A) (t : Test)

theorem marks :
    (((P.instructions delay).terms hk).marks j ν y : ℕ) =
      (P.lifts : ℕ) * (P.copies j ν y : ℕ) := rfl

theorem terms_pair :
    let D := (P.five ν y).reading t
    ((P.instructions delay).terms hk).pair b j ν y t =
      ⟨D.α, D.pair.term (signal k j) false, D.pair.term (signal k j) true⟩ := rfl

theorem rows :
    ((P.five ν y).reading t).pair.rowCount =
      (((P.instructions delay).terms hk).rows b j ν y t : ℕ) :=
  (P.instructions delay).rows hk b j ν y t

end Prescriptions

end
end SectionConjecture.LogBound.OperandLetters
