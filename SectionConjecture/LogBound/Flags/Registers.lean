import Mathlib.Algebra.Group.Subgroup.Basic
import SectionConjecture.LogBound.FiveReadings

/-!
# Two registers in §16

The preimage of PI in the raw first register is Q. It includes the
entire kernel and the equation variables. Only the C,X,N,O sublist
splits off, using the given inclusion f. No splitting of P from Q,
or of the presented subgroup from the full group A, is required.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

abbrev Chain (A : Type) [AddCommGroup A] := ℕ → AddSubgroup A

variable {A : Type} [AddCommGroup A]

/-- A single subgroup flag, extended by zero. -/
def single (Y : AddSubgroup A) : Chain A
  | 0 => ⊤
  | 1 => Y
  | _+2 => ⊥

/-- Convolution with a single subgroup in Lemma 16.1 (`lem:slot`).
The convention is that the whole group is at position zero. -/
def push (Y : AddSubgroup A) (D : Chain A) : Chain A
  | 0 => ⊤
  | i+1 => D (i+1) ⊔ (Y ⊓ D i)

/-- B is the second register. N is a second copy of X. -/
abbrev Scalar (C X O : Type) := C × X × X × O

/-- Data of §16 (`sec:merge`). There are s+1 nonempty digit intervals.
The final subgroup includes the whole preimage of the equation list.
The evaluation at zero vanishes there. -/
structure Registers where
  A : Type
  Q : Type
  C : Type
  X : Type
  O : Type
  [groupA : AddCommGroup A]
  [groupQ : AddCommGroup Q]
  [groupC : AddCommGroup C]
  [groupX : AddCommGroup X]
  [groupO : AddCommGroup O]
  inc : (Q × Scalar C X O) →+ A
  inj : Function.Injective inc
  s : ℕ
  level : Chain Q
  start : level 0 = ⊤
  down : Antitone level
  ph : AddSubgroup Q
  last : level (s+1) ≤ ph

attribute [instance] Registers.groupA Registers.groupQ Registers.groupC
  Registers.groupX Registers.groupO

namespace Registers

variable (r : Registers)

abbrev B := Scalar r.C r.X r.O
abbrev AB := r.A × r.B

def f : r.B →+ r.A := r.inc.comp (.inr r.Q r.B)

def shear : r.AB →+ r.AB where
  toFun x := (x.1 + r.f x.2, x.2)
  map_zero' := by simp
  map_add' x y := by simp; abel

def pair (U : AddSubgroup r.A) (V : AddSubgroup r.B) : AddSubgroup r.AB :=
  (U.prod V).map r.shear

def copy (U : AddSubgroup r.A) : AddSubgroup r.AB := U.prod ⊥

def present (U : AddSubgroup r.Q) (V : AddSubgroup r.B) : AddSubgroup r.A :=
  (U.prod V).map r.inc

def c : AddSubgroup r.B := AddSubgroup.prod ⊤ ⊥

def cx : AddSubgroup r.B := AddSubgroup.prod ⊤ (AddSubgroup.prod ⊤ ⊥)

def cn : AddSubgroup r.B :=
  AddSubgroup.prod ⊤ (AddSubgroup.prod ⊥ (AddSubgroup.prod ⊤ ⊥))

def cxo : AddSubgroup r.B :=
  AddSubgroup.prod ⊤ (AddSubgroup.prod ⊤ (AddSubgroup.prod ⊥ ⊤))

def free : AddSubgroup r.B :=
  AddSubgroup.prod ⊤ (AddSubgroup.prod ⊤ (AddSubgroup.prod ⊤ ⊥))

def opposite : r.X →+ r.B where
  toFun x := (0, x, -x, 0)
  map_zero' := by simp
  map_add' x y := by simp [add_comm]

def G : AddSubgroup r.A := r.present r.ph r.opposite.range

def S : AddSubgroup r.A := r.present ⊤ r.free

def full : AddSubgroup r.A := r.present ⊤ ⊤

def plus : AddSubgroup r.A := r.present ⊤ r.c

def U (j : ℕ) : AddSubgroup r.A := r.present (r.level j) ⊥

/-- On the j-th digit block allow arbitrary higher digits and
impose the vanishing of the constant coefficient in this block. -/
def D (j : ℕ) : AddSubgroup r.A :=
  r.present ((r.ph ⊓ r.level j) ⊔ r.level (j+1)) ⊥

def H : AddSubgroup r.AB := r.pair r.G r.cn

def E : AddSubgroup r.AB := r.copy ⊤

def graph : AddSubgroup r.AB := r.pair ⊥ ⊤

/-- The final case is empty for a single digit interval. -/
def F : Chain r.AB
  | 0 => ⊤
  | 1 => r.plus.prod ⊤
  | 2 => r.plus.prod r.cxo
  | j+3 => if j < r.s then r.copy (r.U (j+1)) else ⊥

def W : Chain r.AB
  | 0 => ⊤
  | 1 => r.S.prod ⊤
  | 2 => r.plus.prod r.cxo
  | 3 => r.pair (r.D 0) r.c
  | j+4 => if j < r.s then r.copy (r.D (j+1)) else ⊥

def Z : Chain r.AB
  | 0 => ⊤
  | 1 => ⊤
  | 2 => r.S.prod r.cxo
  | 3 => r.plus.prod r.c
  | j+4 => if j ≤ r.s then r.copy (r.D j) else ⊥

def V : Chain r.AB
  | 0 => ⊤
  | 1 => ⊤
  | 2 => r.full.prod ⊤
  | 3 => r.pair r.plus r.cx
  | 4 => r.pair (r.D 0) r.c
  | j+5 => if j < r.s then r.copy (r.D (j+1)) else ⊥

def reference : Test → Chain r.AB
  | .H => single r.H
  | .F => r.F
  | .E => single r.E
  | .graph => single r.graph
  | .V => r.V

end Registers

end
end SectionConjecture.LogBound.Flags
