import SectionConjecture.LogBound.ScanReading.Gates
import SectionConjecture.LogBound.Frequency.Scan
import SectionConjecture.LogBound.WindowPrice.Reading
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixAction

/-!
# Use the frequency scan and its transferred second operand at infinity

Equations (21.4) and (22.1). Start with the whole-register cells
realizing the two restored terms. Use the same full cells for
all windows, and apply the specified transfer only on the second
present.
-/

open Matrix

namespace SectionConjecture.LogBound.ScanReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter
open Output (pair)
open WindowPrice (Gates gate gate_surj)
open scoped Kronecker Classical

variable {ι α : Type} {P : ℕ} [NeZero P] {u v : Term α} (p : Fin P)
  {m : ι → ℕ} [∀ i, NeZero (m i)]

open WindowPrice (operand Aligned)

/-- Each full operand has half the dimension of the paired register. -/
theorem half (R : Reg ι) (i : ι) :
    R.bulk i / (pair R).bulk i = (1 : ℝ) / 2 := by
  rw [div_eq_iff ((pair R).bulk.pos i).ne']
  change R.dim i = (1 : ℝ) / 2 * ((Presentation.Frame.const ι Bool).prod R.toFrame).dim i
  rw [Presentation.Frame.dim_prod]
  change R.dim i = (1 : ℝ) / 2 * ((Fintype.card Bool : ℝ) * R.dim i)
  rw [Fintype.card_bool, Nat.cast_ofNat]
  ring

/-- Rescaling the individual cells to the paired register is admissible. -/
theorem paired (W : Env ι) (R : Reg ι) : W.Fits R.bulk (pair R).bulk :=
  Gain.fits (.of_forall (half R))

/-- The full register and a single present have an exact dimension ratio. -/
theorem scaling (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (X : Reg ι) (U : Ultrafilter ι) :
    ∀ᶠ i in U, (pair ((belt P m).prod X)).bulk i / ((rack m).prod X).bulk i =
      2 * (P : ℝ) :=
  .of_forall (Frequency.ratio m X)

variable {W : Env ι} {X : ThermalReg W.thermalScale}
  (S : Output.Family W ((beltP P m ◇ X).toReg) u v)

/-- Insert the two projections only at the last step. -/
def atWindow : Output.Family W ((beltP P m ◇ X).toReg) u v where
  bank := S.bank
  T i := { S.T i with P := fills p m X.toReg i }
  mild := S.mild

/-- The two leaf systems are unchanged. -/
theorem same_series : (atWindow p S).series = S.series := rfl

/-- The independent baseline programs are unchanged. -/
theorem same_base (b : Bool) : (atWindow p S).base b = S.base b := rfl

variable (L : Gates X.toReg)

/-- With these fill projections both last gates satisfy the exact
intertwinings of the independent output calculation. -/
theorem aligned :
    Aligned (atWindow p S) (gates P m L)
      (Frequency.split p m X) (Frequency.split p m X) :=
  .of_forall fun i => ⟨intertwine (m := m) p L i false, intertwine (m := m) p L i true⟩

variable [Presentation.Sound]

/-- The same pair of cells on the full belt supplies both operand
values. The transfer on the second present is any [S] matrix
isomorphism, in particular a given permutation of its coordinates. -/
def complex (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X))
    (a b : Cell W (beltP P m ◇ X))
    (ha : a.plate (paired W _) = operand S (gates P m L) false u)
    (hb : b.plate (paired W _) = operand S (gates P m L) true v)
    (hl : (S.series.nested u).lat ≤ (S.base false).lat)
    (hr : (S.series.nested v).lat ≤ (S.base true).lat) :
    WindowPrice.Reading u v P where
  ι := ι
  W := W
  R := (beltP P m ◇ X).toReg
  T := rackP m ◇ X
  Y := (aisle p m).toFrame.prod X
  Z := (aisle p m).toFrame.prod X
  B := (rack m).toFrame.prod X
  S := atWindow p S
  L := gates P m L
  c := Frequency.split p m X
  e := Frequency.split p m X
  Q := Q.mat
  onto := Q.surj
  aligned := aligned p S L
  dim := scaling P m X.toReg W.U
  left := hl
  right := hr
  x := scan p a
  y := Q.enter (scan p b)
  hx := by
    rw [Frequency.scan_at p a (paired W _) (Gain.fits (scaling P m X.toReg W.U)), ha]
    rfl
  hy := by
    rw [MatrixIso.enter_val, MatrixIso.act, Lat.rescale_self,
      Frequency.scan_at p b (paired W _) (Gain.fits (scaling P m X.toReg W.U)), hb,
      Lat.rescale_push]
    rfl

end
end SectionConjecture.LogBound.ScanReading
