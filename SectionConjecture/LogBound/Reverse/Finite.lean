import SectionConjecture.LogBound.Reverse.Gates
import SectionConjecture.LogBound.ValuedReading.Compiled

/-!
# Reverse pricing on finite-place windows

Lemma 22.2 (`lem:pivot`), §23.7. Interchanging the sealed
terms preserves the clipping letter and the original wire bank.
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

variable [HasFullValueGroup] [ValuedLatticeLaws] {ι α : Type} {W : ValuedEnvironment ι} {R : Reg ι} {u v : Term α}
  {P n : ℕ} [NeZero P] {r : ℝ}

/-- Reverse the two expressions *before* compiling the price.
The wire product and all its sites stay fixed. -/
def flipFinite (A : ValuedReading.Compiled W R u v) : ValuedReading.Compiled W R v u where
  bank := A.bank
  mild := A.mild
  V := A.V
  r b := A.r (!b)
  g := A.g
  hg := A.hg
  o := A.o
  ho := A.ho
  left := A.right
  right := A.left

/-- A finite-place program at one sampled entry. The registers and
even the indexing type of the limiting process may vary. -/
structure Local (u v : Term α) (P : ℕ) [NeZero P] where
  ι : Type
  W : ValuedEnvironment ι
  X : Reg ι
  m : ι → ℕ
  [nonzero : ∀ i, NeZero (m i)]
  A : ValuedReading.Compiled W ((belt P m).prod X) u v
  p : Fin P
  T : Bool → Gate W X
  Q : Gate W ((rack m).prod X)

namespace Local

attribute [local instance] nonzero

/-- The price from the original program. Restating the register fields
keeps kernel reduction of the cell types short. -/
def forward (a : Local u v P) : ValuedWindow.Reading u v P :=
  { a.A.reading a.p a.T a.Q with
    ι := a.ι
    W := a.W
    T := (rack a.m).prod a.X }

/-- For the second order interchange the last gates and invert
the final transfer. The negative price is still gate-free. -/
def backward (a : Local u v P) : ValuedWindow.Reading v u P :=
  { (flipFinite a.A).reading a.p (fun b => a.T (!b)) a.Q.inverse with
    ι := a.ι
    W := a.W
    T := (rack a.m).prod a.X }

/-- The finite-place reverse prices evaluate the very same pair
of operands in the other order, in a different basis. -/
def represents (a : Fin n → Local u v P) (hn : 0 < n) (hr : 0 < r) :
    Present (ValuedWindow.operands (fun i => (a i).backward) hn hr)
      (ValuedWindow.operands (fun i => (a i).forward) hn hr).reverse :=
  present rfl (fun i => finite (a i).Q) (fun _ => rfl) (fun _ => rfl)

end Local

end
end SectionConjecture.LogBound.Reverse
