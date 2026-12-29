import SectionConjecture.LogBound.OperandLetters.Design
import SectionConjecture.LogBound.FiveReadings

/-!
# Four references to one internal array and the H instruction

Proof-PrescribedRows §§5, 8 and trmark 299–301. Freeze the point
tree on the common side, varying only the tree of references on
the same alphabet. The H reading can use a separate design.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel
open PlacementMean FullRows

/-- The common design with its first reference, the other three
reference trees and the arc design. -/
structure Five where
  common : Design
  second : SignalTerms.Tree common.J
  graph : SignalTerms.Tree common.J
  last : SignalTerms.Tree common.J
  arc : Design

namespace Five

variable (W : Five)

/-- The H reference here is unused, since H gets the arc design. -/
def target : Test → SignalTerms.Tree W.common.J
  | .F | .H => W.common.reference
  | .E => W.second
  | .graph => W.graph
  | .V => W.last

/-- Test-dependent reference, leaving point names, digit choices,
placement depth and left tree unchanged. -/
def ordinary (t : Test) : Design := { W.common with reference := W.target t }

/-- The unstruck pair to issue. The comparison direction is decided later. -/
def reading (t : Test) : Design := if t = .H then W.arc else W.ordinary t

@[simp]
theorem reading_H : W.reading .H = W.arc := ite_eq_left rfl

theorem reading_common {t : Test} (ht : t ≠ .H) : W.reading t = W.ordinary t :=
  ite_eq_right ht

@[simp]
theorem reading_F : W.reading .F = W.common := rfl

variable (t : Test)

@[simp]
theorem internal : (W.ordinary t).E false = W.common.E false := rfl

@[simp]
theorem placed_internal :
    (W.ordinary t).placed.tree false = W.common.placed.tree false := rfl

@[simp]
theorem issued_internal : (W.ordinary t).pair.tree false = W.common.pair.tree false := rfl

variable {X : Type*} [MetricSpace X] [CAT.Space X]

/-- All four left template values are literally the same on the common leaves. -/
theorem common_value (f : W.common.I ⊕ W.common.J → X) :
    ((W.ordinary t).E false).value f = W.common.point.value (f ∘ Sum.inl) :=
  W.common.internal f

theorem reference_value (f : W.common.I ⊕ W.common.J → X) :
    ((W.ordinary t).E true).value f = (W.target t).value (f ∘ Sum.inr) :=
  (W.ordinary t).target f

end Five

end
end SectionConjecture.LogBound.OperandLetters
