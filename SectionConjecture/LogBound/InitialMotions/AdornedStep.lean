import SectionConjecture.LogBound.InitialMotions.CopiedGate
import SectionConjecture.LogBound.ScalarSteps.DomeLoops
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.OutputLayout

/-!
# The actual copies of the scalar page

The permutation used to put the active page into the output layout
is the page zip, with the remaining modes left in place. Keep the
same two passive cells when putting a marked step on this register.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.InitialMotions

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT ShiftedLattice
open HodgeBounds RecoveryOrders
open scoped Alphabet Kronecker

variable [Digit] [OperatorBounds] [Stabilize.{1,1}] {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
    (r : RecoveryOrders G F S) {X : Type} [PeriodBounds.Alphabet X] {P : SeedTable}
    (d : SeedPreparation P X) (n : ℕ)

/-- The ancillary page and the remaining modes travel together. -/
abbrev passive : ThermalReg (F.b.env F.side F.price).thermalScale :=
  (F.page n d.W).post ◇ (((r.K n).modes d.pile).safe F.C.mood).post

/-- The ordinary output alphabet, in the order of `RecoveryOrders.adorn`. -/
def place (i : F.ι) : (F.page n X).post i × passive r d n i ≃ (r.table n (X × d.W) d.pile).post i :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((rowZip (pageLen F.B n) X d.W i).prodCongr (Equiv.refl _))

/-- The fixed passive state of the installed scalar program. -/
def dressCell : Stable (Cell (F.b.env F.side F.price)) (passive r d n) :=
  (r.dress n d.anc).val.cell ⊠ (r.restful n d.pile).cell

/-- Put a stable representative on the same terminal page as an ordinary point. -/
def placedCell (x : Stable (Cell (F.b.env F.side F.price)) (F.page n X).post) :
    Stable (Cell (F.b.env F.side F.price)) (r.table n (X × d.W) d.pile).post :=
  run (MatrixIso.perm (X := (F.page n X).post ◇ passive r d n)
    (Y := (r.table n (X × d.W) d.pile).post) (place r d n)) (x ⊠ dressCell r d n)

/-- The active cell and the fixed ancillary cell use the original row zip. -/
theorem place_cell (x : Stable (Cell (F.b.env F.side F.price)) (F.page n X).post) :
    placedCell r d n x =
    run (MatrixIso.perm (X := (F.page n X).post ◇ (F.page n d.W).post)
      (Y := (F.page n (X × d.W)).post) (rowZip (pageLen F.B n) X d.W))
      (x ⊠ (r.dress n d.anc).val.cell) ⊠ (r.restful n d.pile).cell := by
  have h : MatrixIso.perm (X := (F.page n X).post ◇ passive r d n)
      (Y := (r.table n (X × d.W) d.pile).post) (place r d n) =
      (invG (assocG (A := (F.page n X).post) (B := (F.page n d.W).post)
        (C := (((r.K n).modes d.pile).safe F.C.mood).post)) ⨟
          ((MatrixIso.perm (X := (F.page n X).post ◇ (F.page n d.W).post)
        (Y := (F.page n (X × d.W)).post) (rowZip (pageLen F.B n) X d.W)) ⨷ idG) :
        (F.page n X).post ◇ passive r d n ⇝ (r.table n (X × d.W) d.pile).post) := by
    rw [MatrixIso.perm_assocG, MatrixIso.perm_invG, MatrixIso.perm_idG,
      MatrixIso.perm_par, MatrixIso.perm_seq]
    rfl
  rw [placedCell, h, dressCell, run_seq, run_inv_assoc, run_par, run_id]

/-- The extension agrees with the actual output layout on every auxiliary point. -/
theorem place_adorn (x : AuxiliaryCompletion F.C S (F.page n X)) :
    placedCell r d n x.cell = (r.adorn d n x).cell := by
  rw [place_cell]
  rfl

/-- Preserve a distance between arbitrary turned points, including the
outer comparisons to the two prescribed auxiliary points. -/
theorem placed_dist (x y : Stable (Cell (F.b.env F.side F.price)) (F.page n X).post) :
    dist (placedCell r d n x) (placedCell r d n y) = dist x y := by
  rw [placedCell, placedCell, dist_run, dist_pack_right]

/-- Both ends of an actual step can be turned before placing them. -/
theorem step_dist {M : ThermalReg (F.b.env F.side F.price).thermalScale}
    (g : M ◇ (F.page n X).post ⇝ M ◇ (F.page n X).post)
    (x y : Stable (Cell (F.b.env F.side F.price)) (F.page n X).post) :
    dist (run (copiedGate (MatrixIso.perm (X := (F.page n X).post ◇ passive r d n)
        (Y := (r.table n (X × d.W) d.pile).post) (place r d n)) g)
          (basePt M ⊠ placedCell r d n x)) (basePt M ⊠ placedCell r d n y) =
      dist (run g (basePt M ⊠ x)) (basePt M ⊠ y) :=
  copied_distance _ _ x y (dressCell r d n)

variable {H : Type*} [Monoid H] (p : H →* Equiv.Perm X)

/-- Apply the same permutation at every active letter, fixing all passive labels. -/
def placedAction (i : F.ι) :
    H →* Equiv.Perm ((r.table n (X × d.W) d.pile).post i) where
  toFun g := (rowMap (pageLen F.B n) ((p g).prodCongr (Equiv.refl d.W)) i).prodCongr
    (Equiv.refl _)
  map_one' := by
    rw [map_one]
    apply Equiv.ext
    intro x
    rfl
  map_mul' g h := by
    rw [map_mul]
    apply Equiv.ext
    intro x
    rfl

/-- Equivariance with exactly the permutation of the adorned page. -/
theorem place_action (i : F.ι) (g : H) (x : (F.page n X).post i) (z : passive r d n i) :
    placedAction r d n p i g (place r d n i (x,z)) =
      place r d n i (ScalarSteps.pageAction F n p i g x,z) := rfl

end SectionConjecture.LogBound.InitialMotions
