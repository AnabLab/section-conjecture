import SectionConjecture.LogBound.ScanReading.Complex
import SectionConjecture.LogBound.ValuedAction.Scale
import SectionConjecture.LogBound.ValuedWindow.Reading

/-!
# Realize the valued reading by the same scan as at infinity

Equations (21.4) and (22.1). Use the same fill projections, passive
last gates and dimension ratios as in the complex calculation. The
two whole-register points are independent of the selected window.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open Filter ValuedAction
open Output (pair)
open WindowPrice (Gates gate gate_surj)
open ValuedWindow (operand Aligned)
open ScanReading (gates fills intertwine half scaling)
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι α : Type} {W : ValuedEnvironment ι}
  {P : ℕ} [NeZero P] {u v : Term α} (p : Fin P) {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- The original register occupies one half of the paired register. -/
theorem paired (W : ValuedEnvironment ι) (R : Reg ι) : W.Fits R.bulk (pair R).bulk :=
  ValuedGain.fits (.of_forall (half R))

variable {X : Reg ι} (S : ValuedOutput.Family W ((belt P m).prod X) u v)

/-- Only the two projections depend on the window. -/
def atWindow : ValuedOutput.Family W ((belt P m).prod X) u v where
  bank := S.bank
  T i := { S.T i with P := fills p m X i }
  mild := S.mild

/-- The expression is evaluated on the same sources for every window. -/
theorem same_series : (atWindow p S).series = S.series := rfl

/-- The independent bounds also precede the choice of window. -/
theorem same_base (b : Bool) : (atWindow p S).base b = S.base b := rfl

variable (L : Gates X)

/-- The two filling maps intertwine the two last gates at this place. -/
theorem aligned :
    Aligned (atWindow p S) (gates P m L) (cutAt p m X) (cutAt p m X) :=
  .of_forall fun i => ⟨intertwine (m := m) p L i false, intertwine (m := m) p L i true⟩

variable [ValuedLatticeLaws]

/-- Apply the transfer just to the second present, using a single
window index for the two subquotients and the scored programs. -/
def reading (Q : Gate W ((rack m).prod X))
    (a b : ValuedOriginComponent W ((belt P m).prod X))
    (ha : plate a (paired W _) = operand S (gates P m L) false u)
    (hb : plate b (paired W _) = operand S (gates P m L) true v)
    (hl : (S.series.nested u).lat ≤ (S.base false).lat)
    (hr : (S.series.nested v).lat ≤ (S.base true).lat) :
    ValuedWindow.Reading u v P where
  ι := ι
  W := W
  R := (belt P m).prod X
  T := (rack m).prod X
  Y := (aisle p m).toFrame.prod X
  Z := (aisle p m).toFrame.prod X
  B := (rack m).toFrame.prod X
  S := atWindow p S
  L := gates P m L
  c := cutAt p m X
  e := cutAt p m X
  Q := Q.mat
  onto := Q.onto
  aligned := aligned p S L
  dim := scaling P m X W.U
  left := hl
  right := hr
  x := scan p a
  y := Q.act (scan p b)
  hx := by
    rw [scan_at p a (paired W _) (ValuedGain.fits (scaling P m X W.U)), ha]
    rfl
  hy := by
    rw [transfer_at p b (paired W _) (ValuedGain.fits (scaling P m X W.U)) Q, hb]
    rfl

end
end SectionConjecture.LogBound.ValuedReading
