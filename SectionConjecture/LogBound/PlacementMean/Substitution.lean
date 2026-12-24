import SectionConjecture.LogBound.SignalTerms.Tree
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center

/-!
# Evaluating whole trees of block gates

Addendum, Lemma 22.1 (W1)–(W2). Isometries commute with
evaluation, so a common tensor factor passes through every
intermediate chord. Replacing each leaf of one instruction by
a full instruction realizes the product of the two expressions.
-/

namespace SectionConjecture.LogBound.PlacementMean

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Circuit CAT

variable {R : Type*} [GateSystem R] {X : R → Type*} [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [IsometricGates X]
    {A B : R}

variable {α β : Type}

/-- Replace each block by another geodesic instruction. -/
def substitute (T : SignalTerms.Tree α) (g : α → SignalTerms.Tree β) :
    SignalTerms.Tree β :=
  match T with
  | .leaf a => g a
  | .mix u v t => .mix (substitute u g) (substitute v g) t

section
variable {Y Z : Type*} [MetricSpace Y] [Space Y] [MetricSpace Z] [Space Z]

/-- Evaluation with an isometry applied to all leaves. -/
theorem carry (T : SignalTerms.Tree α) {h : Y → Z} (hh : Isometry h)
    (f : α → Y) (g : α → Z) (he : ∀ a, g a = h (f a)) :
    T.value g = h (T.value f) := by
  induction T with
  | leaf a => exact he _
  | mix u v t hu hv => rw [SignalTerms.Tree.value, SignalTerms.Tree.value, map_chord hh, hu, hv]

/-- Read an expanded tree by evaluating the inserted blocks first. -/
theorem blocks (T : SignalTerms.Tree α) (g : α → SignalTerms.Tree β) (f : β → Y) :
    (substitute T g).value f = T.value (fun a => (g a).value f) := by
  induction T with
  | leaf => rfl
  | mix u v t hu hv => rw [substitute, SignalTerms.Tree.value, hu, hv, SignalTerms.Tree.value]

end

/-- Product of instructions, with each pair of leaf labels retained. -/
def product (T : SignalTerms.Tree α) (U : SignalTerms.Tree β) :
    SignalTerms.Tree (α × β) :=
  substitute T fun a => substitute U fun b => .leaf (a, b)

/-- A full product is again one geodesic expression in block leaves. -/
theorem product_value (T : SignalTerms.Tree α) (U : SignalTerms.Tree β)
    (f : α → X A) (g : β → X B) :
    (product T U).value (fun i => f i.1 ⊠ g i.2) = T.value f ⊠ U.value g := by
  rw [product, blocks]
  apply carry T (isometry_pack_right _) f
  intro a
  rw [blocks]
  exact carry U (isometry_pack_left _) g _ (fun _ => rfl)

end
end SectionConjecture.LogBound.PlacementMean
