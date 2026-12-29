import SectionConjecture.LogBound.BoundaryCosts.GroupedCharts
import SectionConjecture.LogBound.PlacementMean.Substitution

/-!
# One geodesic tree for all realizations of a meal

Proof-NativePanel §4 and the column comparison of #2098. Index the
leaves by their occurrences. Erasing labels keeps every chord and
commutes with passing from a preparation to its menu.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafPlacement

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT
open HodgeBounds VolumeComparison PlacementMean
open scoped Alphabet unitInterval

variable {α β : Type*}

/-- The part of the preparation shared by all choices of leaf data. -/
def layout (a : Rope Unit α) : Rope Unit Unit := a.map fun _ => ()

/-- Relabelling, in particular passing to the menu, keeps the layout. -/
theorem layout_map (a : Rope Unit α) (g : α → β) : layout (a.map g) = layout a := by
  induction a with
  | leaf => rfl
  | seg t a b ha hb => exact congrArg₂ (Rope.seg t) ha hb

/-- One slot per occurrence, even for repeated leaves. -/
def Slot : Rope Unit Unit → Type
  | .leaf _ => Unit
  | .seg _ a b => Slot a ⊕ Slot b

instance finiteSlot (a : Rope Unit Unit) : Finite (Slot a) := by
  induction a with
  | leaf => exact inferInstanceAs (Finite Unit)
  | seg t a b ha hb => exact inferInstanceAs (Finite (Slot a ⊕ Slot b))

/-- The instruction in the alphabet of its own slots. -/
def tree : (a : Rope Unit Unit) → SignalTerms.Tree (Slot a)
  | .leaf _ => .leaf ()
  | .seg t a b => .mix (substitute (tree a) fun i => .leaf (.inl i))
      (substitute (tree b) fun j => .leaf (.inr j)) (t ())

/-- Read the original label in each slot. -/
def entry : (a : Rope Unit α) → Slot (layout a) → α
  | .leaf x => fun _ => x
  | .seg _ a b => Sum.elim (entry a) (entry b)

variable {Z : Type*} [MetricSpace Z] [Space Z]

/-- Both branches see precisely the restrictions of the same function. -/
theorem value_seg (a b : Rope Unit Unit) (t : Unit → I) (f : Slot (.seg t a b) → Z) :
    (tree (.seg t a b)).value f = chord ((tree a).value fun i => f (.inl i))
      ((tree b).value fun j => f (.inr j)) (t ()) := by
  rw [tree, SignalTerms.Tree.value, blocks, blocks]
  rfl

/-- One evaluation per slot suffices, with the actual chord parameters. -/
theorem value (a : Rope Unit α) (f : α → Z) :
    (tree (layout a)).value (fun i => f (entry a i)) = a.read (pure ()) f := by
  induction a with
  | leaf => rfl
  | seg t a b ha hb =>
    have ht : t = fun _ => t () := by funext x; cases x; rfl
    rw [ht, Rope.read, tendsto_const_nhds.limUnder_eq, ← ha, ← hb]
    exact value_seg (layout a) (layout b) (fun _ => t ())
      (fun i => f (entry (.seg (fun _ => t ()) a b) i))

end
end SectionConjecture.LogBound.LeafPlacement
