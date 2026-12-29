import SectionConjecture.LogBound.SeedEstimates.CentralInput
import SectionConjecture.LogBound.SeedEstimates.LabelledLeaf

/-!
# The wire action of a prescribed page

Trmark 298–318 and 372–378. Read the relabelling of the original page
on its dual wire. Joining blocks preserves their order, anchors are
unchanged and the seed acts by its specified dyadic matrix.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Grid Transport DigitWindows CircleSeed
open scoped Alphabet Grid

namespace M5.FrameReset

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} (d : ∀ b (K : Region), R b K.len → GL (ι b) ℤ_[2])
    {σ τ : BlockShape} {U V : PairedData} (p : BlockPage ι R σ U)

/-- The action dual to relabelling the original list of inputs. -/
def wireChange : U.W →+ U.W :=
  (U.trEquiv U).symm (inputChange d p).symm.toAddMonoidHom

/-- The transpose acts by the inverse relabelling. -/
theorem tr_wireChange :
    U.tr U (wireChange d p) = (inputChange d p).symm.toAddMonoidHom :=
  (U.trEquiv U).apply_symm_apply _

/-- Combining lists uses their original order on both factors. -/
theorem wireChange_join (q : BlockPage ι R τ V) :
    wireChange d (p.join q) = (wireChange d p).prodMap (wireChange d q) := by
  apply (PairedData.trEquiv _ _).injective
  change PairedData.tr _ _ _ = PairedData.tr _ _ _
  rw [tr_wireChange]
  symm
  refine (PairedData.tr_eq_iff ..).mpr fun x w => ?_
  rw [PairedData.char_prod, PairedData.char_prod]
  exact congrArg₂ (· + ·)
    ((PairedData.tr_eq_iff ..).mp (tr_wireChange d p) x.1 w.1)
    ((PairedData.tr_eq_iff ..).mp (tr_wireChange d q) x.2 w.2)

/-- Neither the hot nor the cold anchor changes during the reset. -/
theorem wireChange_anchor (hot : Bool) (K : Region) (n : FI) :
    wireChange d (BlockPage.anchor hot K n) = .id _ := by
  apply (PairedData.trEquiv _ _).injective
  change PairedData.tr _ _ _ = PairedData.tr _ _ _
  rw [tr_wireChange, PairedData.tr_id]
  rfl

end M5.FrameReset

namespace CircleSeed.OrdinaryTree.LeafSeat
open M5.FrameReset

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {P : Type*}
    {band : P → Region} {n : FI} (s : LeafSeat I R band n)
    (d : ∀ b (K : Region), R b K.len → GL (I b).α ℤ_[2])

/-- Use the actual shift of the selected grade in the occurrence's frame. -/
def seatShift (π : P) : GL n.α ℤ_[2] :=
  s.index ▸ d s.block (band π) (s.grade π)

/-- The hot block stays fixed and the given grade moves the second block. -/
theorem wireChange_page (π : P) :
    wireChange d (s.page π) =
      (AddMonoidHom.id (Band.regionWire (band π) n).W).prodMap
        (copP (band π) (s.seatShift d π).val) := by
  unfold page pageWire shape
  rw [wireChange_join, wireChange_anchor]
  apply congrArg (AddMonoidHom.prodMap _)
  obtain ⟨b, rfl, grade⟩ := s
  apply (PairedData.trEquiv _ _).injective
  change PairedData.tr _ _ _ = PairedData.tr _ _ _
  rw [tr_wireChange, PairedData.tr_copP, copP_eq]
  apply AddMonoidHom.ext
  intro x
  let g := d b (band π) (grade π)
  change ((ccontra (Word (band π))) (reduceP (band π) g))⁻¹ x =
    cop (reduceP (band π) g).valᵀ x
  rw [← map_inv, ccontra_cop, inv_inv]

end CircleSeed.OrdinaryTree.LeafSeat
end SectionConjecture.LogBound.SeedEstimates
