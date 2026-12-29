import SectionConjecture.LogBound.MarkedWindows.TemplateProducts
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArchData

/-!
# An ordered template product in the complex cell

O4 and O5 of the log bound work list (#2098); trmean.tex 37–109 and
`blueprint/Proof-TemplateProducts.md` §§4–5.

At infinity a moving point is a product of digit templates `ValuedProducts.templates` next to an
unused register at the origin, moved by a permutation of the ports. The operand calculation uses
the product `ArchProducts.templates` in a `Cell` instead. If each digit template has the expected
image in the cell, then so does the whole point.

* `ValuedProducts.DigitCell.toCell_templates`: the product of the digits, without padding.
* `ValuedProducts.digitCell`: the product next to the unused register, after the permutation.

`LeafLinks.toCell_templates` proves the first identity when the digits are warm and dyadic and the
widths are nonnegative; here the compatibility of each digit is a hypothesis instead.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ValuedProducts

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit
open HodgeBounds.FourierGates ShiftedLattice TapTemplates

variable {ι : Type} [OperatorBounds]
    (F : Pod ι) (T : GHZ.System F.W) {g : ℕ}
    (D : Fin g → Safe F.C.mood) (u : Fin g → ℝ)

/-- The target of O4 and O5 of #2098: if the template of width `u j` on each digit register `D j`
becomes the template of the system `T` in the cell, then the product of the digit templates next
to the origin of an unused register `Y`, moved to `X` by the port permutation `π`, becomes the
corresponding product of templates of `T`, moved by the same `π`. -/
def digitCellGoal : Prop :=
  (∀ j, (F.C.ghz (D j) 0 (u j)).toCell = T.ghz (D j).post 0 (u j)) →
  ∀ (X Y : Safe F.C.mood) (π : ∀ i, (row D ◇ Y) i ≃ X i),
    (run (AdmissibleGate.perm π) (templates F.C D u ⊠ hallO F.C Y)).toCell =
    run (MatrixIso.perm (X := ArchProducts.row (fun j => (D j).post) ◇ Y.post)
      (Y := X.post) π)
      (ArchProducts.templates T (fun j => (D j).post) u ⊠ cellO F.W Y.post)

/-- The product of the digit templates becomes the product of the templates of `T` in the cell, if
each digit template does. By induction on the number of digits: both products split off digit zero
and use the same tuple coordinates `Fin.consEquiv`. -/
theorem DigitCell.toCell_templates
    (h : ∀ j, (F.C.ghz (D j) 0 (u j)).toCell = T.ghz (D j).post 0 (u j)) :
    (templates F.C D u).toCell = ArchProducts.templates T (fun j => (D j).post) u := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [templates, Zone.toCell_run, Zone.toCell_pack, h 0,
      ih (Fin.tail D) (Fin.tail u) fun j => h j.succ, ArchProducts.templates]
    rfl

/-- **An ordered template product in the complex cell** (O4 and O5 of #2098; trmean.tex 37–109;
Proof-TemplateProducts §§4–5): `digitCellGoal` holds for all digit registers `D` and widths `u`.
If each digit template becomes the template of `T` in the cell, so does their ordered product with
an unused register at the origin, after any permutation of the ports.

Proof: `Zone.toCell_run`, `Zone.toCell_pack` and `Zone.toCell_hallO` reduce this to
`DigitCell.toCell_templates`; the matrix of the permutation gate is the permutation matrix of the
same `π`. -/
theorem digitCell : digitCellGoal F T D u := by
  intro h X Y π
  rw [Zone.toCell_run, Zone.toCell_pack, Zone.toCell_hallO, DigitCell.toCell_templates F T D u h]

end SectionConjecture.LogBound.ValuedProducts
