import SectionConjecture.LogBound.OperandLetters.FinitePlans

/-!
# Passing each placed gate to the corresponding atom

Proof-TemplateProducts §§5–6. Keep all occupied slots. Supply the
identity on the clipping atom independently of any leaf motion.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel
open PlacementMean FullRows

namespace Design

variable (D : Design) {Y : Type*}

/-- The gate family on the alphabet actually used in the terms. -/
def copies (base : Y)
    (V : (D.I ⊕ D.J) × Option (Slot D.q × List Bool) → Y) : D.α → Y
  | .base => base
  | .point (i, r) => V (.inl i, some r)
  | .ref (j, r) => V (.inr j, some r)

variable (base : Y) (V : (D.I ⊕ D.J) × Option (Slot D.q × List Bool) → Y)

@[simp]
theorem copies_o : D.copies base V D.pair.o = base := rfl

@[simp]
theorem copies_point (i : D.I) (r : Slot D.q × List Bool) :
    D.copies base V (.point (i, r)) = V (.inl i, some r) := rfl

@[simp]
theorem copies_ref (j : D.J) (r : Slot D.q × List Bool) :
    D.copies base V (.ref (j, r)) = V (.inr j, some r) := rfl

theorem copies_all {P : Y → Prop} (ho : P base) (hv : ∀ l r, P (V (l, some r))) :
    ∀ a, P (D.copies base V a)
  | .base => ho
  | .point (i, r) => hv (.inl i) r
  | .ref (j, r) => hv (.inr j) r

/-- The actual product input is unchanged. Only the address at which
one reads each gate has changed. -/
theorem copies_value {X : Type*} [MetricSpace X] [CAT.Space X] (act : Y → X) (e : Bool) :
    (D.pair.tree e).value (fun a => act (D.copies base V a)) =
      (D.placed.tree e).value (fun ci => act (V ci)) :=
  D.evaluate e _ _ (fun _ _ => rfl) (fun _ _ => rfl)

end Design

end
end SectionConjecture.LogBound.OperandLetters
