import SectionConjecture.LogBound.LeafGates.Reading

/-!
# Coordinates of the transported unit

Trmean 37–109. Reindexing is conjugation by precisely the
permutation used in the physical preparation, also for the inverse.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

open OAI.Analysis.PermutationMatrix

variable {ι : Type} {C : PriceSystem ι} {A B : Reg ι} (e : ∀ i, A i ≃ B i)
    (m : ArithmeticPlans.Action C A) (i : ι)

theorem onRows_mat :
    (onRows (B := B) e m).mat i = reindex (e i) (e i) (m.mat i) := by
  rw [reindex_pmat, Matrix.mul_assoc]
  rfl

theorem onRows_back :
    (onRows (B := B) e m).back i = reindex (e i) (e i) (m.back i) := by
  rw [reindex_pmat]
  rfl

variable {J L : Type} [Fintype J] [Field L] {p : Port J L .arch}
    {U : (Matrix (A i) (A i) (Puiseux J L))ˣ}

theorem onRows_reads (h : Reads p U (m.mat i) (m.back i)) :
    Reads p (glReindex (e i) U) ((onRows (B := B) e m).mat i)
      ((onRows (B := B) e m).back i) := by
  rw [onRows_mat, onRows_back]
  exact h.relabel (e i)

end
end SectionConjecture.LogBound.LeafGates
