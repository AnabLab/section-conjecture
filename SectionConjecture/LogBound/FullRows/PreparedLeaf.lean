import SectionConjecture.LogBound.FullRows.PointRows
import SectionConjecture.LogBound.FullRows.LeafMatched

/-!
# A point leaf followed by a preparation permutation

Bridge between the explicit sheet leaves of #3766 and the H leaves of #3765 (doubt 4a/4b in
#3672; part of #2120). In a bank row the point gate of a letter is its moving leaf times the
preparation permutation (`OperandSheets.Placement.point`). This is again the point gate of a point
leaf: the same leaf with the ports of the modem relabelled by the preparation and the template
permutation composed with it.

* `PointLeaf.prepare`: the point leaf followed by a permutation `π` of the ports.
* `PointLeaf.prepare_gate`: its gate over `qbar` is the gate times `glPerm π`.
* `PointLeaf.stored_prepare`, `PointLeaf.prepare_point`: if the gate is stored for `s`, so is the
  prepared gate, and the prepared point gate over `K` is the point gate times `glPerm π`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux

namespace PointLeaf

variable {L K P : Type} [Fintype L] [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {n d : ℕ} [NeZero n] [NeZero d]

/-- **The point leaf followed by the permutation `π` of the ports**: the ports of the modem are
relabelled by `π⁻¹` and the template permutation becomes `τ * π`. -/
def prepare (x : PointLeaf n d L P) (π : Equiv.Perm P) : PointLeaf n d L P :=
  { x with eM := x.eM.trans π.symm, τ := x.τ * π }

omit [Fintype P] [DecidableEq P] in
/-- Relabelling the ports by `π⁻¹` and composing the row permutation with `π` is the column
permutation by `π`. -/
theorem reindex_prepare {X R : Type} (M : Matrix X X R) (e : X ≃ P) (τ π : Equiv.Perm P) :
    (Matrix.reindex (e.trans π.symm) (e.trans π.symm) M).submatrix (τ * π).symm id =
      ((Matrix.reindex e e M).submatrix τ.symm id).submatrix id π := by
  ext p q
  simp [Equiv.Perm.mul_def]

variable (js jc : L) (ι : K →+* qbar) {ζ : K} (h : IsPrimitiveRoot ζ d)
  (x : PointLeaf n d L P) (π : Equiv.Perm P)

omit [Fintype L] [NumberField K] in
/-- The gate of the prepared leaf is the gate followed by `glPerm π`. -/
theorem prepare_gate :
    (x.prepare π).gate js jc n d ι h = x.gate js jc n d ι h * glPerm (Puiseux L qbar) π := by
  apply Units.ext
  rw [Units.val_mul, gate_def, gate_def, leafGate_val, leafGate_val, glPerm_val, Equiv.mul_pmat]
  exact reindex_prepare _ x.eM x.τ π

variable {js jc ι h x} {e : L → ℕ+} {s : GrowthBudget K e}

/-- If the gate is stored for `s`, so is the prepared gate. -/
theorem stored_prepare (hs : Stored ι s (x.gate js jc n d ι h)) :
    Stored ι s ((x.prepare π).gate js jc n d ι h) := by
  have := hs.mul (Stored.perm (s := 0) π)
  rw [GrowthBudget.merge_zero] at this
  rw [prepare_gate]
  exact this

/-- If the gate is stored, the prepared point gate over `K` is the point gate followed by
`glPerm π`. -/
theorem prepare_point (hs : Stored ι s (x.gate js jc n d ι h)) :
    (x.prepare π).point js jc n d ι h = x.point js jc n d ι h * glPerm (Puiseux L K) π := by
  rw [point_def, point_def, prepare_gate, ← hs.upU_downU, ← upU_glPerm (φ := ι), ← map_mul]
  simp only [downU_up]

end PointLeaf

end

end SectionConjecture.LogBound.FullRows
