import SectionConjecture.LogBound.PassiveWindows.TemplatePair
import SectionConjecture.LogBound.FullRows.Marked

/-!
# Addresses of the placed operands

Proof-TemplateProducts §§4–6 and trmean 67–88. Use different names
for the gated copies and the references. Only placed letters are read
by the expanded trees. This matters for the identity at the clipping
address, where there is no leaf motion.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel
open PlacementMean FullRows

variable {I J : Type} {n : ℕ}

/-- A placement slot and the word of binary shears of that placement. -/
abbrev Address (I : Type) (n : ℕ) := I × Slot n × List Bool

/-- All the point copies, reference copies and the common clipping letter. -/
abbrev Alphabet (I J : Type) (n : ℕ) := Atom (Address I n) (Address J n)

/-- Read each copy at the placement and shear word of the template expansion. -/
def letter : (I ⊕ J) × Option (Slot n × List Bool) → Alphabet I J n
  | (_, none) => .base
  | (.inl i, some w) => .point (i, w)
  | (.inr j, some w) => .ref (j, w)

@[simp]
theorem none_letter (z : I ⊕ J) : letter (n := n) (z, none) = .base := by
  cases z <;> rfl

@[simp]
theorem point_letter (i : I) (w : Slot n × List Bool) :
    letter (J := J) (.inl i, some w) = .point (i, w) := rfl

@[simp]
theorem ref_letter (j : J) (w : Slot n × List Bool) :
    letter (I := I) (.inr j, some w) = .ref (j, w) := rfl

variable {X : Type*} [MetricSpace X] [CAT.Space X]

/-- Equality on the occupied slots suffices to evaluate either operand.
In particular there is no requirement on an unused clipping slot. -/
theorem occupied (E : SignalTerms.Tree (I ⊕ J))
    (S : (I ⊕ J) → SignalTerms.Tree (List Bool))
    (v : Alphabet I J n → X) (w : (I ⊕ J) × Option (Slot n × List Bool) → X)
    (h : ∀ l r, v (letter (l, some r)) = w (l, some r)) :
    (substitute (graft E (fun l => expansion (S l) n))
      (fun a => .leaf (letter a))).value v =
    (graft E (fun l => expansion (S l) n)).value w := by
  simp only [graft, expansion, blocks, SignalTerms.Tree.value, h]

end
end SectionConjecture.LogBound.OperandLetters
