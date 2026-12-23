import SectionConjecture.LogBound.Reverse.Gates
import SectionConjecture.LogBound.ScanReading.Compiled
import SectionConjecture.LogBound.WindowPrice.List

/-!
# Reverse pricing on complex windows

Lemma 22.2 (`lem:pivot`), §23.7. The two prices can use
the same register even if the operand changes the passive gates.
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

open Matrix Tensor Schanuel.Pairing Schanuel.Window

variable {ι α : Type} {W : Env ι} {R : ThermalReg W.thermalScale} {u v : Term α}
  {P n : ℕ} [NeZero P] {r : ℝ} [Presentation.Sound]

/-- Reverse the two expressions *before* compiling the price.
The wire product and all its sites stay fixed. -/
def flipComplex (A : ScanReading.Compiled W R u v) : ScanReading.Compiled W R v u where
  bank := A.bank
  mild := A.mild
  V := A.V
  r b := A.r (!b)
  g := A.g
  hg := A.hg
  left := A.right
  right := A.left

/-- A complex program at one sampled entry. The registers and
even the indexing type of the limiting process may vary. -/
structure Arch (u v : Term α) (P : ℕ) [NeZero P] where
  ι : Type
  W : Env ι
  X : ThermalReg W.thermalScale
  m : ι → ℕ
  [nonzero : ∀ i, NeZero (m i)]
  A : ScanReading.Compiled W (beltP P m ◇ X) u v
  p : Fin P
  T : Bool → X ⇝ X
  Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)

namespace Arch

attribute [local instance] nonzero

/-- The price from the original program. Restating the register fields
keeps kernel reduction of the cell types short. -/
def forward (a : Arch u v P) : WindowPrice.Reading u v P :=
  { a.A.reading a.p a.T a.Q with
    ι := a.ι
    W := a.W
    T := rackP a.m ◇ a.X }

/-- For the second order interchange the last gates and invert
the final transfer. The negative price is still gate-free. -/
def backward (a : Arch u v P) : WindowPrice.Reading v u P :=
  { (flipComplex a.A).reading a.p (fun b => a.T (!b)) (invG a.Q) with
    ι := a.ι
    W := a.W
    T := rackP a.m ◇ a.X }

variable [HasCellAction]

/-- The complex reverse prices evaluate the very same pair
of operands in the other order, in a different basis. -/
def represents (a : Fin n → Arch u v P) (hn : 0 < n) (hr : 0 < r) :
    Present (WindowPrice.operands (fun i => (a i).backward) hn hr)
      (WindowPrice.operands (fun i => (a i).forward) hn hr).reverse :=
  present rfl (fun i => complex (a i).Q) (fun _ => rfl) (fun _ => rfl)

end Arch

end
end SectionConjecture.LogBound.Reverse
