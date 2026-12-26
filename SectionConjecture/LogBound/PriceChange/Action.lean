import SectionConjecture.LogBound.PriceChange.Cell
import SectionConjecture.LogBound.LeafLinks.Bridge

/-!
# Gates and tensor products under a change of prices

Section 23.8 and addendum W2. The same price change is used on
every register, before and after the tensor product.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence.Schanuel
open Presentation Circuit ShiftedLattice

variable {ι : Type} {W : Env ι} {p' : ∀ i, ThermalPrice.Thermal (W.t i)}
    (he : ∀ᶠ i in W.U, W.price i = p' i)
    [Sound] [HasCellAction] {X Y : ThermalReg W.thermalScale}

/-- A gate acts on the same representative by the same push-forward. -/
theorem cell_run (g : X ⇝ Y) (x : Cell W X) :
    cell he (run g x) = run g (cell he x) := by
  apply Cell.ext
  rw [cell_val, Cell.run_val, Cell.run_val, cell_val, MatrixIso.act, MatrixIso.act,
    lat_push, lat_rescale]

/-- The tensor product commutes with the change of prices. -/
theorem cell_pack (x : Cell W X) (y : Cell W Y) :
    cell he (x ⊠ y) = cell he x ⊠ cell he y := by
  obtain ⟨p, hp, ex⟩ := x.small
  obtain ⟨q, hq, ey⟩ := y.small
  change p.lat = x.val at ex
  change q.lat = y.val at ey
  have ex' : (cell he x).val = (rep p' p).lat := by rw [cell_val, ← ex, lat_rep]
  have ey' : (cell he y).val = (rep p' q).lat := by rw [cell_val, ← ey, lat_rep]
  apply Cell.ext
  rw [cell_val, Cell.pack_val x y hp hq ex.symm ey.symm,
    Cell.pack_val _ _ (show (rep p' p).Small from hp) (show (rep p' q).Small from hq) ex' ey',
    lat_rescale, lat_rep]
  rfl

omit [HasCellAction] in
/-- Chord parameters are unchanged, including the endpoints. -/
theorem cell_chord (x y : Cell W X) (t : unitInterval) :
    cell he (CAT.chord x y t) = CAT.chord (cell he x) (cell he y) t :=
  CAT.map_chord (cell_isometry he X) x y t

end
end SectionConjecture.LogBound.PriceChange
