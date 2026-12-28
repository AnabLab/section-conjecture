import SectionConjecture.LogBound.PriceChange.FixedTerminal

/-!
# The moving output change on the arithmetic H bank

Trmean 23–35. Apply the permutation to nominated moving coordinates
after the internal gates and before the scalar action. Every frequency
uses the same permutation. The reference operand has identity last gate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit Window FullRows OperandLetters OperandSheets PlacementMean
open scoped Classical

variable {δ : Type} (X Z Y : Reg δ) (i : δ) (n : ℕ)
    {J L : Type} [Field L]

local notation "pages" => X.prod (Z.prod Y)

section PaddedReset

variable (a : Padded (X.prod (Z.prod Y)) i n) (ρ : Equiv.Perm (X i))

/-- On the first operand act on the moving page only, in the given
numbering of the bank ports. Leave the other operand alone. -/
def resetPorts (b : Bool) : Equiv.Perm a.2.1.port :=
  if b then 1 else
    (a.2.2.symm.trans ((Equiv.refl (Fin n)).prodCongr
      ((ρ.prodCongr (Equiv.refl (Z i × Y i))).prodCongr (Equiv.refl (a.1 i))))).trans a.2.2

/-- Every belt index and every unused input gives the same moving reset. -/
theorem resetPorts_apply (k : Fin n) (x : X i) (z : Z i) (y : Y i) (c : a.1 i) :
    resetPorts X Z Y i n a ρ false (a.2.2 (k, (x, z, y), c)) =
      a.2.2 (k, (ρ x, z, y), c) := by
  simp only [resetPorts, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]

/-- The last gate in the order D J b, with the previous scalar unit
D J acting on the transport and scalar pages. -/
def resetLast (u : Air J L (Z i × Y i)) (b : Bool) : (Block a.2.1 J L)ˣ :=
  last X Z Y i n u a b * glPerm (Puiseux J L) (resetPorts X Z Y i n a ρ b)

private theorem resetPorts_matrix :
    glPerm (Puiseux J L) (resetPorts X Z Y i n a ρ false) =
      glReindex a.2.2 (glTens ((1 : Air J L (Fin n)),
        glTens (glTens (glPerm (Puiseux J L) ρ, (1 : Air J L (Z i × Y i))),
          (1 : Air J L (a.1 i))))) := by
  apply Units.ext
  rw [glPerm_val, glReindex_val]
  simp only [resetPorts, Bool.false_eq_true, ↓reduceIte, Equiv.pmat_trans,
    Equiv.reindex_pmat, Equiv.pmat_prodCongr, Equiv.pmat_refl, glTens_val,
    glPerm_val, Units.val_one, Matrix.mul_assoc]

private theorem tens_product {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (p p' : Air J L U) (q q' : Air J L V) :
    glTens (p, q) * glTens (p', q') = glTens (p * p', q * q') :=
  (map_mul glTens (p, q) (p', q')).symm

/-- In page order the actions on the moving and scalar pages are a
tensor product. The belt and the copies carry identities. -/
theorem resetLast_tensor (u : Air J L (Z i × Y i)) (b : Bool) :
    resetLast X Z Y i n a ρ u b =
      if b then 1 else glReindex a.2.2 (glTens ((1 : Air J L (Fin n)),
        glTens (glTens (glPerm (Puiseux J L) ρ, u), (1 : Air J L (a.1 i))))) := by
  cases b
  · unfold resetLast
    rw [resetPorts_matrix]
    simp only [last, Bool.false_eq_true, ↓reduceIte]
    rw [← map_mul]
    simp only [tens_product, one_mul, mul_one]
  · simp [resetLast, last, resetPorts]

variable [Fintype J] [NumberField L]

/-- The moving change adds zero to the old terminal budget. -/
theorem resetLast_carries (u : Air J L (Z i × Y i))
    {e : J → ℕ+} {s : GrowthBudget L e} (hu : s.Carries u) (b : Bool) :
    s.Carries (resetLast X Z Y i n a ρ u b) := by
  have h := (last_carries X Z Y i n u a hu b).mul
    ((0 : GrowthBudget L e).carries_glPerm (resetPorts X Z Y i n a ρ b))
  rw [GrowthBudget.merge_zero] at h
  exact h

end PaddedReset

section Issued

variable (P : ℕ) [NeZero P] (m : δ → ℕ) [∀ i, NeZero (m i)]
    (D : Design) (A : ∀ l, Fin (D.g l) → Reg δ) (cf : ∀ l j i, GHZ.Config (A l j i))
    (π : ∀ l i, (X.prod (Z.prod Y)) i ≃ ∀ j, A l j i) (t ε : ℝ)
    {h : ℕ} (u : Fin h → Air J L (Z i × Y i)) (ρ : Fin h → Equiv.Perm (X i))

local notation "wb₀" => issuedBank X Z Y P m D A cf π i t ε
private abbrev resetPad : Padded (pages) i (P * m i) :=
  ⟨pad (pages) D.q, (wb₀).bank.W.gen.portLayout, leg (pages) P m t ε D.q i⟩

local notation "pad₀" => resetPad X Z Y i P m D A cf π t ε

/-- A different final change is permitted at each issued marking,
including at different lifts over one window. -/
def issuedReset (x : Fin h) : Bool → (Block (wb₀).bank.W.gen.portLayout J L)ˣ :=
  resetLast X Z Y i (P * m i) (pad₀) (ρ x) (u x)

theorem issuedReset_factor (x : Fin h) (b : Bool) :
    issuedReset X Z Y i P m D A cf π t ε u ρ x b =
      issuedLast X Z Y P m D A cf π i t ε u x b *
        glPerm (Puiseux J L) (resetPorts X Z Y i (P * m i) (pad₀) (ρ x) b) := rfl

variable [Fintype J] [NumberField L]

theorem issuedReset_carries {e : J → ℕ+} {s : GrowthBudget L e}
    (hu : ∀ x, s.Carries (u x)) :
    ∀ x b, s.Carries (issuedReset X Z Y i P m D A cf π t ε u ρ x b) :=
  fun x => resetLast_carries X Z Y i (P * m i) (pad₀) (ρ x) (u x) (hu x)

/-- The original window with only its last gates changed. In particular
the initial motion, preparation, present and future cuts are the old ones. -/
theorem issuedReset_window (x : Fin h) (pp : Fin P)
    (g : D.I → (Block (wb₀).bank.W.gen.portLayout J L)ˣ) :
    window (pages) P m D A cf π i pp t ε g
      (issuedReset X Z Y i P m D A cf π t ε u ρ x) =
    { window (pages) P m D A cf π i pp t ε g
        (issuedLast X Z Y P m D A cf π i t ε u x) with
      last := fun b => issuedLast X Z Y P m D A cf π i t ε u x b *
        glPerm (Puiseux J L) (resetPorts X Z Y i (P * m i) (pad₀) (ρ x) b) } := rfl

variable (x : Fin h) (pp : Fin P) (g : D.I → (Block (issuedBank X Z Y P m D A cf π i t ε).bank.W.gen.portLayout J L)ˣ)

local notation "original" =>
  window (pages) P m D A cf π i pp t ε g (issuedLast X Z Y P m D A cf π i t ε u x)
local notation "changed" =>
  window (pages) P m D A cf π i pp t ε g (issuedReset X Z Y i P m D A cf π t ε u ρ x)

/-- Holding back both last gates gives the original internal operand. -/
theorem issuedReset_internal : (changed).internal = (original).internal := rfl

/-- A payment for the old window pays for the new one at the same price. -/
theorem issuedReset_paid {e : J → ℕ+} {s : GrowthBudget L e}
    (pay : (original).Paid s) : (changed).Paid s := by
  refine ⟨pay.motion, fun b => ?_⟩
  have H := (pay.last b).mul
    ((0 : GrowthBudget L e).carries_glPerm (resetPorts X Z Y i (P * m i) (pad₀) (ρ x) b))
  rw [GrowthBudget.merge_zero] at H
  exact H

end Issued

end
end SectionConjecture.LogBound.PriceChange.FixedPorts
