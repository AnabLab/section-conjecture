import SectionConjecture.LogBound.LeafTemplates.Widths
import SectionConjecture.LogBound.LeafPlacement.Layout

/-!
# Slot temperatures from the common menu

Trmark 296–316. Transport slots explicitly through the equality
of the preparation menu and the fixed menu. This retains their
multiplicities and order even when several forms coincide.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation
open HodgeBounds TapTemplates ValuedProducts
open AdmissibleGate AdmissibleGate.PermTrace
open scoped Alphabet

open VolumeComparison LeafPlacement

private theorem cast_left {a a' b b' : Rope Unit Unit} (t : Unit → unitInterval)
    (ha : a = a') (hb : b = b') (i : Slot a) :
    cast (congrArg Slot (congrArg₂ (Rope.seg t) ha hb)) (Sum.inl i) =
      Sum.inl (cast (congrArg Slot ha) i) := by
  cases ha
  cases hb
  rfl

private theorem cast_right {a a' b b' : Rope Unit Unit} (t : Unit → unitInterval)
    (ha : a = a') (hb : b = b') (i : Slot b) :
    cast (congrArg Slot (congrArg₂ (Rope.seg t) ha hb)) (Sum.inr i) =
      Sum.inr (cast (congrArg Slot hb) i) := by
  cases ha
  cases hb
  rfl

theorem entry_map {α β : Type*} (a : Rope Unit α) (f : α → β) (i : Slot (layout a)) :
    entry (a.map f) (cast (congrArg Slot (layout_map a f).symm) i) = f (entry a i) := by
  induction a with
  | leaf => rfl
  | seg t a b ha hb =>
    change Slot (layout a) ⊕ Slot (layout b) at i
    cases i with
    | inl i =>
      exact (congrArg (entry (.seg t (a.map f) (b.map f)))
        (cast_left t (layout_map a f).symm (layout_map b f).symm i)).trans (ha i)
    | inr i =>
      exact (congrArg (entry (.seg t (a.map f) (b.map f)))
        (cast_right t (layout_map a f).symm (layout_map b f).symm i)).trans (hb i)

variable [Digit] {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X] {q : Pile}
    (a : SeedTree P X q) {m : Menu} (h : a.menu = m)

include h in
/-- Identify the physical slots with the slots of the common menu. -/
theorem same : layout a = layout m := (layout_menu a).symm.trans (congrArg layout h)

private theorem atSlot_cast {w : Rope Unit Unit} (e : layout a = w) (i : Slot w) :
    atSlot a e i = entry a (cast (congrArg Slot e.symm) i) := by
  cases e
  rfl

/-- Each slot has precisely the form fixed by the menu. -/
theorem form (i : Slot (layout m)) :
    (atSlot a (same a h) i).form = entry m i := by
  subst m
  rw [atSlot_cast]
  have z := entry_map a SeedLeaf.form (cast (congrArg Slot (layout_menu a)) i)
  have y : cast (congrArg Slot (layout_map a SeedLeaf.form).symm)
      (cast (congrArg Slot (layout_menu a)) i) = i := by
    rw [cast_cast]
    exact cast_eq rfl i
  exact z.symm.trans (congrArg (entry a.menu) y)

end
end SectionConjecture.LogBound.LeafTemplates
