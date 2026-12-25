import SectionConjecture.LogBound.FlagChanges.Carries

/-!
# Four simultaneous changes of the reference flags

Section 21.7 (`sec:fivechecks`), after Lemma 20.2 (`lem:nominated`).
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open Flags
variable {r t : Registers}

/-- Data needed from the change of polynomial coordinates. The
levels end at the last tested interval. The copy of the equations
and the kernel of the presentation are retained. -/
structure Aligned (a : Change r t) : Prop where
  count : r.s = t.s
  U : ∀ i, i ≤ r.s → Carries a.left (r.U i) (t.U i)
  D : ∀ i, i ≤ r.s → Carries a.left (r.D i) (t.D i)

namespace Aligned

variable {a : Change r t} (p : Aligned a)

include p

/-- Carry every level of F, even for one digit interval. -/
theorem first (i : ℕ) : Carries a.both (r.F i) (t.F i) := by
  have h := a.present (Carries.top _) a.c
  match i with
  | 0 => exact Carries.top _
  | 1 => exact h.prod (Carries.top _)
  | 2 => exact h.prod a.cxo
  | j+3 =>
    rw [Registers.F, Registers.F, ← p.count]
    split
    · exact (p.U (j+1) (by omega)).prod (Carries.bot _)
    · exact Carries.bot _

/-- The first digit test is sheared with the scalar constant.
Later ones are copied with the second register set to zero. -/
theorem second (i : ℕ) : Carries a.both (r.V i) (t.V i) := by
  match i with
  | 0 => exact Carries.top _
  | 1 => exact Carries.top _
  | 2 => exact (a.present (Carries.top _) (Carries.top _)).prod (Carries.top _)
  | 3 => exact a.pair (a.present (Carries.top _) a.c) a.cx
  | 4 => exact a.pair (p.D 0 (Nat.zero_le _)) a.c
  | j+5 =>
    rw [Registers.V, Registers.V, ← p.count]
    split
    · exact (p.D (j+1) (by omega)).prod (Carries.bot _)
    · exact Carries.bot _

/-- The four simultaneous correspondences. H is measured at
the arc frame directly. -/
theorem all (j : Test) (hj : j ≠ .H) (i : ℕ) :
    Carries a.both (r.reference j i) (t.reference j i) := by
  cases j with
  | H => exact (hj rfl).elim
  | F => exact p.first i
  | V => exact p.second i
  | E =>
    match i with
    | 0 => exact Carries.top _
    | 1 => exact (Carries.top a.left).prod (Carries.bot a.right)
    | _+2 => exact Carries.bot _
  | graph =>
    match i with
    | 0 => exact Carries.top _
    | 1 => exact a.pair (Carries.bot _) (Carries.top _)
    | _+2 => exact Carries.bot _

end Aligned

end
end SectionConjecture.LogBound.FlagChanges
