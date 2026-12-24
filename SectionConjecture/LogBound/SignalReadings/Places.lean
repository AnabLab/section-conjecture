import SectionConjecture.LogBound.SignalReadings.Transport
import SectionConjecture.LogBound.OperandTests.Endpoints

/-!
# Reading the original endpoints in window coordinates

Sections 21.7 and 23.8. Allow any isometric identification with
the receiving lattice at each index. Choose the pair on the arc
only for H, before dividing by the signal divisor from the ledger.
-/

namespace SectionConjecture.LogBound.SignalReadings

noncomputable section
open Flags Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
open scoped Classical

variable {n : ℕ} {X : Type} [PseudoMetricSpace X] {P : Operands.{1} n}
    {R : ℝ}

/-- Actual endpoints in a local chart, with the same coordinate change
applied to the two operands. -/
def Places (p : OperandTests.Points P) (x y : Fin n → X) : Prop :=
  ∀ k, ∃ f : X → P.X k, Isometry f ∧ p.x k = f (x k) ∧ p.y k = f (y k)

/-- A different coordinate choice is allowed at each window. -/
theorem Places.value {p : OperandTests.Points P} {x y : Fin n → X}
    (h : Places p x y) (k : Fin n) : p.distances k = dist (x k) (y k) / P.R := by
  obtain ⟨f, hf, hx, hy⟩ := h k
  rw [OperandTests.Points.distances, hx, hy, hf.dist_eq]

variable {g : Flags.Transport} {a : Test} {Q : Operands.{1} g.arc.n}

/-- Each pair occupies its own lattice of the charged reverse program.
For the common tests use the point before moving the marked labels. -/
def Displays (g : Flags.Transport) (a : Test) {Q : Operands.{1} g.arc.n}
    (p : OperandTests.Points Q) : Prop :=
  if a = Test.H then Places p g.arc.z (g.arc.reference Test.H)
  else Places p g.point (g.ref a)

/-- This determines the entry in the normalized transport, with the
unpermuted H index and the original common indices. -/
theorem Displays.value {p : OperandTests.Points Q} (e : Displays g a p)
    (h : 0 < R) (hr : Q.R = R) (k : Fin g.arc.n) :
    p.distances k = (transport h g).actual a k := by
  rw [actual, ← hr]
  unfold Displays at e
  unfold Flags.Transport.actual
  split_ifs at e ⊢ <;> exact e.value k

end
end SectionConjecture.LogBound.SignalReadings
