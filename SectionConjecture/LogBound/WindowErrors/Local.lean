import SectionConjecture.LogBound.WindowErrors.Sum
import SectionConjecture.LogBound.Reverse.Finite

/-!
# Reading a whole row on the receiving side

Lemma 22.1 (`lem:compile5`) and §23.8. For one marking the
compiled terms and both final passive gates are fixed before
the present window is selected. The transfer on the right may
depend on that window.
-/

namespace SectionConjecture.LogBound.WindowErrors

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.Window (belt rack)
open ValuedAction
open ValuedScan (scan)
open Flags Volume OperandTests
open scoped Classical ValuedScan

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
variable [HasFullValueGroup] [ValuedLatticeLaws]
    {α : Type} {u v : Term α} {P : ℕ} [NeZero P]

/-- One finite-place program for a whole row of windows. -/
structure Local (u v : Term α) (P : ℕ) [NeZero P] where
  ι : Type
  W : ValuedEnvironment ι
  X : Reg ι
  m : ι → ℕ
  [nonzero : ∀ i, NeZero (m i)]
  A : ValuedReading.Compiled W ((belt P m).prod X) u v
  T : Bool → Gate W X
  Q : Fin P → Gate W ((rack m).prod X)

namespace Local

attribute [local instance] nonzero
variable (a : Local u v P)

/-- The full lattice before the choice of present. -/
abbrev full := ValuedOriginComponent a.W ((belt P a.m).prod a.X)

/-- Use the same compiled family at every window of this row. -/
def entry (i : Fin P) : Reverse.Local u v P where
  ι := a.ι
  W := a.W
  X := a.X
  m := a.m
  A := a.A
  p := i
  T := a.T
  Q := a.Q i

/-- The compiled term before the passive gate. -/
def output (z : Term α) : a.full := z.read fun b => (a.A.V b).act a.A.g

/-- The true full operand is scanned after its last passive gate. -/
def left (x : a.full) (i : Fin P) :=
  scan i (((a.T false).passive (belt P a.m)).act x)

/-- Apply the transfer to the true second operand at the same window. -/
def right (y : a.full) (i : Fin P) :=
  (a.Q i).act (scan i (((a.T true).passive (belt P a.m)).act y))

/-- The first RMS comparison, in the order of Change.first. -/
theorem left_rms (x : a.full) :
    rms (fun i => dist (a.left x i) (a.entry i).forward.x) ≤ dist x (a.output u) := by
  have h := (a.T false).rms x (a.output u)
    (fun _ : Fin P => Gate.identity a.W ((rack a.m).prod a.X))
  simp only [Gate.fixed] at h
  exact h

/-- The second RMS comparison retains the transfers at each window. -/
theorem right_rms (y : a.full) :
    rms (fun i => dist (a.right y i) (a.entry i).forward.y) ≤ dist y (a.output v) :=
  (a.T true).rms y (a.output v) a.Q

end Local

end
end SectionConjecture.LogBound.WindowErrors
