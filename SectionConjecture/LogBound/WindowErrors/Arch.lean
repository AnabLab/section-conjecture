import SectionConjecture.LogBound.WindowErrors.Sum
import SectionConjecture.LogBound.Reverse.Complex
import SectionConjecture.LogBound.ScanReading.Clipping

/-!
# Reading all the complex windows at a marking

Lemma 22.1 (`lem:compile5`) and §23.8. Work in the phase
of the actual complex program. The transfer may still change
from one selected window to the next.
-/

namespace SectionConjecture.LogBound.WindowErrors

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice
open Flags Volume OperandTests
open scoped Classical

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
variable [Presentation.Sound] {α : Type} {u v : Term α} {P : ℕ} [NeZero P]

/-- One full archimedean program, with its window-specific transfers. -/
structure Arch (u v : Term α) (P : ℕ) [NeZero P] where
  ι : Type
  W : Env ι
  X : ThermalReg W.thermalScale
  m : ι → ℕ
  [nonzero : ∀ i, NeZero (m i)]
  A : ScanReading.Compiled W (beltP P m ◇ X) u v
  T : Bool → X ⇝ X
  Q : Fin P → (rackP m ◇ X) ⇝ (rackP m ◇ X)

namespace Arch

attribute [local instance] nonzero
variable (a : Arch u v P)

/-- The space of the two operands before selecting a window. -/
abbrev full := Cell a.W (beltP P a.m ◇ a.X)

/-- Select a window of the same program. -/
def entry (i : Fin P) : Reverse.Arch u v P where
  ι := a.ι
  W := a.W
  X := a.X
  m := a.m
  A := a.A
  p := i
  T := a.T
  Q := a.Q i

/-- The compiled output before the passive gate. -/
def output (z : Term α) : a.full := z.read fun b => (a.A.V b).enter a.A.g

/-- Project the original first operand after the last passive gate. -/
def left (x : a.full) (i : Fin P) :=
  scan i (((MatrixIso.ident (beltP P a.m)).par (a.T false)).enter x)

/-- Use the same transfer for the original second operand and its approximation. -/
def right (y : a.full) (i : Fin P) :=
  (a.Q i).enter (scan i (((MatrixIso.ident (beltP P a.m)).par (a.T true)).enter y))

variable [HasCellAction]

/-- The first bound is oriented from the compiled reading to the original point. -/
theorem left_rms (x : a.full) :
    rms (fun i => dist (a.entry i).forward.x (a.left x i)) ≤ dist (a.output u) x := by
  have h := ScanReading.rms (a.output u) x (a.T false) (fun _ : Fin P => idG)
  simp only [ScanReading.identity] at h
  exact h

/-- The same projection bound holds in the presence of the right transfer. -/
theorem right_rms (y : a.full) :
    rms (fun i => dist (a.entry i).forward.y (a.right y i)) ≤ dist (a.output v) y :=
  ScanReading.rms (a.output v) y (a.T true) a.Q

end Arch

end
end SectionConjecture.LogBound.WindowErrors
