import SectionConjecture.LogBound.Reverse.Change
import SectionConjecture.LogBound.ValuedAction.Transfer
import SectionConjecture.LogBound.ScanReading.Product

/-!
# Change of present by the two transfer operators

Lemma 22.2 (`lem:pivot`) and §23.7. In the reverse program
only the transfer is inverted. On the finite component one has
to check invertibility on the full component, including points
outside the clipped interval.
-/

namespace SectionConjecture.LogBound.Reverse

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel Schanuel.ShiftedLattice
open Volume Construction
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open Schanuel.Presentation Schanuel.Circuit
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open ValuedAction
open scoped Classical ValuedScan

variable {ι : Type}

/-- The original complex change of basis with the inverse as
the change of basis for the reverse pricing. -/
def complex [Presentation.Sound] [HasCellAction] {W : Env ι} {R : ThermalReg W.thermalScale}
    (Q : R ⇝ R) : Change (Cell W R) (Cell W R) where
  e :=
    { toFun := Q.enter
      invFun := (invG Q).enter
      left_inv x := by rw [ScanReading.enter_eq, ScanReading.enter_eq, run_inv]
      right_inv x := by
        rw [ScanReading.enter_eq, ScanReading.enter_eq, ← run_seq, inv_seq_self, run_id] }
  calls x y s := by
    change call (Q.enter x) (Q.enter y) s = _
    rw [ScanReading.enter_eq, ScanReading.enter_eq, LatticeAction.call_run]

variable [HasFullValueGroup] [ValuedLatticeLaws] {W : ValuedEnvironment ι} {R : Reg ι}

/-- The two inverse arrows supplied by the matrix unit operate
on the actual finite-place component. No determinant-one
assumption is made. -/
def finite (Q : Gate W R) :
    Change (ValuedOriginComponent W R) (ValuedOriginComponent W R) where
  e :=
    { toFun := Q.act
      invFun := Q.inverse.act
      left_inv x := by
        apply Component.ext
        exact ValuedLattice.push_eq_of_inverse Q.left (Q.backward x) (Q.forward x)
      right_inv x := by
        apply Component.ext
        exact ValuedLattice.push_eq_of_inverse Q.right (Q.inverse.backward x)
          (Q.inverse.forward x) }
  calls := Q.calls

end
end SectionConjecture.LogBound.Reverse
