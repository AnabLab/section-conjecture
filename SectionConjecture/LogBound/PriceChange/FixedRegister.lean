import SectionConjecture.LogBound.LeafLinks.SpareSwap
import SectionConjecture.LogBound.PriceChange.FixedDigits

/-!
# Reprice a fixed arithmetic chart

Trmean 53–88. The change of prices commutes with the product
description. The trailing origin moves to the first digit by
the same arithmetic permutation at every sample.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedDigits

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open LeafTemplates ArchProducts LeafLinks

variable {ι : Type} {X : Reg ι} {g : ℕ} (d : FixedDigits X g)

/-- Digit coordinates on the original register. -/
abbrev order (i : ι) : X i ≃ ∀ j, d.padded j i :=
  spareSwap (X := X) d.D d.B d.π i

variable {b : ChargeScale ι} {s : ι → Side}
    {p p' : ∀ i, ThermalPrice.Thermal (b.t i)}
    [OperatorBounds] (L : FlagTests.FlagTemplateLaws (.arch b s p))
    (L' : FlagTests.FlagTemplateLaws (.arch b s p'))
    (T : GHZ.System (b.env s p')) (hs : b.step = b.eps)
    (he : ∀ᶠ i in b.U, p i = p' i)

local notation "send" => PriceChange.cell (W := b.env s p) (p' := p') he

include L L' hs in
/-- Evaluate at any sample, keeping the preassigned physical permutation. -/
theorem read (hx : (X.safe b.arch).post.Warm)
    (u : Fin g → ℝ) (hu : ∀ j, 0 ≤ u j) :
    send (d.point (.arch b s p) u).toCell =
      run (MatrixIso.perm (X := row (d.thermal b)) (Y := (X.safe b.arch).post)
        fun i => (d.order i).symm)
        (templates T (d.thermal b) (Fin.cons 0 u)) := by
  let D := fun j => (d.D j).safe b.arch
  have hw : ∀ j, (D j).Warm := fun j => d.warm (warm_safe (b := b) hs hx) j.succ
  have hd : ∀ j, (D j).toReg.Dyadic := (dyadic_factors hx.dyadic d.D d.B d.π).1
  have h := toCell_spareSwap (X := X.safe b.arch) L' T hs D (d.B.safe b.arch) u hw hd hu d.π
  change (d.point (.arch b s p') u).toCell = _ at h
  refine Eq.trans ?_ h
  unfold point
  rw [Zone.toCell_run, Zone.toCell_pack, Zone.toCell_hallO, cell_run, cell_pack, cell_origin,
    cell_templates L T hs he D u hw hd hu, Zone.toCell_run, Zone.toCell_pack,
    Zone.toCell_hallO, LeafLinks.toCell_templates L' T hs D u hw hd hu]
  rfl

end
end SectionConjecture.LogBound.PriceChange.FixedDigits
