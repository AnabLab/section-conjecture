import SectionConjecture.LogBound.LeafColumns.Phase

/-!
# Uniformly bounded arrays of sampled matrices

Trwindow 209–221. To bound the block diagonal operator, choose
on each page the column of largest norm and apply the through-cloud
bound to that column. The number of columns can grow arbitrarily.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

open Filter Topology HodgeBounds.FourierGates LeafGates

variable {ι : Type} {F : Pod ι} {X Y : Safe F.C.mood}
open AdmissibleGate OAI.Analysis.MatrixNorm
open scoped Matrix.Norms.L2Operator

/-- A limit on all through-cloud columns controls the entire block
diagonal, with no factor depending on the number of columns. -/
theorem limited (J : Reg ι) (M : ∀ i, J i → Matrix (X i) (X i) ℂ)
    (h : ∀ j : Batch.Index J, Limited F.C.mood (X := X) (Y := X) (fun i => M i (j i))) :
    Limited F.C.mood (X := (F.safe J ◇ X : Safe F.C.mood)) (Y := (F.safe J ◇ X : Safe F.C.mood))
      (fun i => rowBlockDiagonal (M i)) := by
  classical
  choose j hj using fun i => Finite.exists_max (fun s => ‖M i s‖)
  obtain ⟨L, hL⟩ := h j
  refine ⟨L, ?_⟩
  filter_upwards [hL] with i hi
  change ValuationType.arch.On (rowBlockDiagonal (M i)) _
  rw [ValuationType.on_arch, l2_norm_rowBlockDiagonal]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
    fun s => (hj i s).trans (ValuationType.on_arch.mp hi)

/-- The assembled belt has determinant of norm one if each column does. -/
theorem det_block {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : A → Matrix B B ℂ) (h : ∀ j, ‖(M j).det‖ = 1) :
    ‖(rowBlockDiagonal M).det‖ = 1 := by
  simp only [rowBlockDiagonal, det_reindex_self, det_blockDiagonal, norm_prod, h,
    Finset.prod_const_one]

end
end SectionConjecture.LogBound.LeafColumns
