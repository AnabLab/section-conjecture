import SectionConjecture.LogBound.PriceChange.PaidReference

/-!
# Arithmetic readings after independent changes at the two ends

Trcal 449–495 and pojunction 146–201. Store the two permutation
matrices together with the original paid unit, before choosing a port.
The input and output changes need not coincide.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance FullRows
open Equiv (Perm)

namespace Piece

variable {J K X : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}
    [Fintype X] [DecidableEq X] {p : Port J K .arch} {u : Piece K e X} {M : Matrix X X ℂ}

/-- A permutation has a constant unit and zero price at every place. -/
def wire (f : Perm X) : Piece K e X := ⟨0, glPerm _ f⟩

/-- Both directions converge absolutely and the reading is the given permutation. -/
theorem wire_reads (f : Perm X) :
    Reads p (wire (e := e) f) (f.pmat ℂ) :=
  ⟨GrowthBudget.carries_glPerm _ f, AbsoluteGate.perm f, Port.evalM_pmat p f⟩

/-- Choose the input marking and restore the output marking. -/
def changeEnds (u : Piece K e X) (f d : Perm X) : Piece K e X :=
  (wire d.symm).mul (u.mul (wire f))

omit [Fintype J] in
/-- The arithmetic price, including the inverse, is unchanged. -/
theorem changeEnds_cost (u : Piece K e X) (f d : Perm X) :
    (u.changeEnds f d).cost = u.cost := by
  simp only [changeEnds, wire, mul, GrowthBudget.zero_merge, GrowthBudget.merge_zero]

/-- At the original port the new unit reads the matrix between the new coordinates. -/
theorem Reads.changeEnds (h : Reads p u M) (f d : Perm X) :
    Reads p (u.changeEnds f d) (d.symm.pmat ℂ * (M * f.pmat ℂ)) :=
  (wire_reads d.symm).mul (h.mul (wire_reads f))

end Piece
end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
