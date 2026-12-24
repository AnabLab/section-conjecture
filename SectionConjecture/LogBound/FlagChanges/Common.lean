import SectionConjecture.LogBound.FlagChanges.Columns
import SectionConjecture.LogBound.FlagChanges.Diagonal

/-!
# A shared change on the full register

Section 21.7 (`sec:fivechecks`) and Addendum Proposition `prop:L202`.
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations

variable {K : Region} {Z : Systems} {a b : Ingress Z K h d}
variable {m s : ℕ} {ν : Request h d}

/-- Finite data of a change of markings, before introducing
any request or imposing any of the flag conditions. -/
structure Transition (a b : Ingress Z K h d) where
  moving : AddAut (Columns Z.moving.α K)
  torus : AddAut (Columns Z.duplicate.α K)
  others : Others Z.shape K
  frame : ShortTranslations.Frame h K.len
  carries : Carries moving a.allowed b.allowed
  coeff : ∀ x, torus (a.coeff x) = b.coeff (carries.restrict x)
  poly : ∀ x, b.poly (carries.restrict x) = frame.act d (a.poly x)

namespace Transition

variable (t : Transition a b)

/-- Retain the equation coordinates and both copies of the
toric coefficients. -/
def change (s : ℕ) (ν : Request h d) :
    Change (a.central.registers s ν) (b.central.registers s (origin h d)) :=
  columns (matched t.carries t.coeff) t.others s ν (origin h d)

/-- Once the short digits agree the same change works on all
levels of the translated references, for every input. -/
theorem aligned (hc : Agrees m ν t.frame.c)
    (hw : ∀ j : ℕ, j ≤ s → Even.cut s K.len (j+1) - Even.cut s K.len j ≤ m) :
    Aligned (t.change s ν) := by
  refine aligned_columns (matched t.carries t.coeff) t.others t.frame hc ?_ hw
  intro y
  obtain ⟨x, rfl⟩ := a.graph.surjective y
  rw [on_graph t.carries t.coeff, b.read, a.read]
  exact t.poly x

end Transition

end
end SectionConjecture.LogBound.FlagChanges
