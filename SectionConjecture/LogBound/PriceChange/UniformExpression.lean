import SectionConjecture.LogBound.LeafTemplates.Board
import SectionConjecture.LogBound.PriceChange.UniformDisplay

/-!
# Uniform digit layouts of pre-gate states

Trmean 37–109, Proof-PrescribedRows §§1–2. The arithmetic row
maps and the mode registers are fixed by the plan. Resolve each
static expression and each leaf using those maps at all prices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation HodgeBounds
open LeafPlacement LeafTemplates UniformPoint
open scoped Alphabet

variable [OperatorBounds] {ι : Type}

theorem UniformPrefixes.of_eq {X : Reg ι} {x y : UniformPoint X} {u : List ℝ}
    (h : UniformPrefixes x u) (he : ∀ C, y C = x C) : UniformPrefixes y u := by
  rwa [show y = x from funext he]

variable [Digit] {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X] {q : Pile}
    (K : ArithmeticPlans ι)

/-- The row permutation of an expression works at all prices. -/
theorem uniform_warm (a : SeedExpr X) :
    UniformPrefixes (X := K.row X) (fun C => K.warm C a) (heat K.k a.form) := by
  induction a with
  | tile X t =>
    exact (UniformPrefixes.digit (X := K.row X) (K.k * max t 0)).of_eq
      fun C => K.warm_tile C t
  | tensor a b ha hb =>
    exact ((ha.prod hb).permute (Y := K.row (_ × _)) (rowZip K.l _ _)).of_eq
      fun C => K.warm_tensor C a b
  | perm e a ha =>
    exact (ha.permute (Y := K.row _) (rowMap K.l e)).of_eq fun C => K.warm_perm C e a

/-- Every resting mode and message register is part of the spare factor. -/
theorem uniform_seed (a : SeedLeaf P X q) :
    UniformPrefixes (X := K.table X q) (fun C => before K C a) (widths K.k a.form) := by
  induction a with
  | known q a =>
    have h := (uniform_warm K a).prod (UniformPrefixes.origin (K.modes q))
    rw [List.append_nil] at h
    exact h.of_eq fun C => K.dine_known C _ a
  | shot j a =>
    have h := ((UniformPrefixes.origin (K.row (P.M j))).prod (uniform_warm K a)).prod
      (UniformPrefixes.origin K.M)
    rw [List.nil_append, List.append_nil] at h
    refine (h.permute (Y := K.table _ .one) (K.serve P j)).of_eq fun C => ?_
    unfold before
    erw [K.dine_shot (j := j) (e := a), Mov.act_ident]
  | tensor a b ha hb =>
    exact ((ha.prod hb).permute (Y := K.table _ _) (K.join _ _ _ _)).of_eq
      fun C => K.dine_tensor C _ (.leaf a) (.leaf b)
  | perm e a ha =>
    exact (ha.permute (Y := K.table _ _) (K.send _ e)).of_eq
      fun C => K.dine_perm C _ e (.leaf a)

variable {m : Menu}

/-- The digit list is already ordered by the arithmetic menu. -/
theorem uniform_slot_prefixes (a : SeedTree P X q) (h : a.menu = m)
    (i : Slot (layout m)) :
    UniformPrefixes (X := K.table X q) (fun C => before K C (atSlot a (same a h) i))
      (sites K.k m i) := by
  have ha := uniform_seed K (atSlot a (same a h) i)
  rw [form a h i] at ha
  exact ha

variable {Q : SeedTable} {Y : Type} [PeriodBounds.Alphabet Y] {p : Pile} {m' : Menu}

/-- The same digit chart for the moving and scalar pre-gate points at
every price. Each side keeps its own table, mode and menu. -/
theorem uniform_pair_display (L : ArithmeticPlans ι)
    (a : SeedTree P X q) (b : SeedTree Q Y p)
    (h : a.menu = m) (h' : b.menu = m') (i : Slot (layout m)) (j : Slot (layout m')) :
    UniformDisplay (X := (K.table X q).prod (L.table Y p))
      (fun C => before K C (atSlot a (same a h) i) ⊠ before L C (atSlot b (same b h') j))
      (sites K.k m i ++ sites L.k m' j) :=
  ((uniform_slot_prefixes K a h i).prod (uniform_slot_prefixes L b h' j)).finish

end
end SectionConjecture.LogBound.PriceChange
