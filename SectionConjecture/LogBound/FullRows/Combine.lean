import SectionConjecture.LogBound.FullRows.Interface
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ProductBudget

/-!
# Combining stored gates

The leaf gates of the full rows (22.3) are products of the prepared moving and scalar factors,
on a common product of registers (addendum, proof of Proposition L22.1, item (W1); trchoice.tex
§23.1). Each factor is built in its own variables and on its own ports and is stored over the
number field `K` (`Stored`). This file shows that stored gates stay stored under the operations
used to combine them, with the merged budget:

* `Stored.one`, `Stored.inv`: the identity and inverses;
* `Stored.mul`: products on the same ports;
* `Stored.kron`: Kronecker products on the product of the ports;
* `Stored.reindex`: reindexing the ports along a bijection;
* `Stored.kron_one`, `Stored.one_kron`, `Stored.reindex_kron_one`: a stored gate on one register,
  the identity on the others, keeps its budget (as for the ordinary factors wired into the scalar
  register).

Each follows from the corresponding law of openai/math's `GrowthBudget.Carries`
(`ArithmeticTests/ProductBudget.lean`) for the descended gates, since carrying a gate along `φ`
(`upU`) commutes with these operations.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Groups
open scoped Kronecker

variable {J K X Y : Type} [Field K] [NumberField K] [Fintype J] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {e : J → ℕ+} {φ : K →+* qbar} {s t : GrowthBudget K e}
  {g : Air J qbar X} {h : Air J qbar X}

omit [NumberField K] [Fintype J] in
/-- Carrying along `φ` commutes with Kronecker products. -/
theorem upU_glTens (A : Air J K X) (B : Air J K Y) :
    upU φ (glTens (A, B)) = glTens (upU φ A, upU φ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [upU_val, Matrix.kroneckerMap_apply, map_mul]

omit [NumberField K] [Fintype J] in
/-- Carrying along `φ` commutes with reindexing. -/
theorem upU_glReindex (d : X ≃ Y) (A : Air J K X) :
    upU φ (glReindex d A) = glReindex d (upU φ A) := by
  ext i j
  simp [upU_val, glReindex]

namespace Stored

/-- The identity is stored for every budget. -/
theorem one : Stored φ s (1 : Air J qbar X) := by
  rw [← map_one (upU φ)]
  exact of_carries s.carries_one

/-- The inverse of a stored gate is stored for the same budget. -/
theorem inv (hg : Stored φ s g) : Stored φ s g⁻¹ := by
  rw [← hg.upU_downU, ← map_inv]
  exact of_carries ⟨hg.carries.2, by simpa only [inv_inv] using hg.carries.1⟩

/-- A product of stored gates is stored for the merged budget. -/
theorem mul (hg : Stored φ s g) (hh : Stored φ t h) : Stored φ (s.merge t) (g * h) := by
  rw [← hg.upU_downU, ← hh.upU_downU, ← map_mul]
  exact of_carries (hg.carries.mul hh.carries)

/-- A Kronecker product of stored gates is stored for the merged budget. -/
theorem kron {h : Air J qbar Y} (hg : Stored φ s g) (hh : Stored φ t h) :
    Stored φ (s.merge t) (glTens (g, h)) := by
  rw [← hg.upU_downU, ← hh.upU_downU, ← upU_glTens]
  exact of_carries (hg.carries.kron hh.carries)

/-- Reindexing the ports of a stored gate keeps it stored for the same budget. -/
theorem reindex (hg : Stored φ s g) (d : X ≃ Y) : Stored φ s (glReindex d g) := by
  rw [← hg.upU_downU, ← upU_glReindex]
  exact of_carries (hg.carries.reindex d)

/-- A stored gate, tensored with the identity on another register, is stored for the same
budget. -/
theorem kron_one (hg : Stored φ s g) : Stored φ s (glTens (g, (1 : Air J qbar Y))) := by
  have := hg.kron (Stored.one (s := 0) (X := Y))
  rwa [GrowthBudget.merge_zero] at this

/-- The identity on a register, tensored with a stored gate, is stored for the budget of the
gate. -/
theorem one_kron {h : Air J qbar Y} (hh : Stored φ s h) :
    Stored φ s (glTens ((1 : Air J qbar X), h)) := by
  have := (Stored.one (s := 0) (X := X)).kron hh
  rwa [GrowthBudget.zero_merge] at this

/-- **A stored gate wired into one register**: the gate on `X`, the identity on `Y`, reindexed
to the ports `Z` along `d`, is stored for the budget of the gate. -/
theorem reindex_kron_one {Z : Type} [Fintype Z] [DecidableEq Z] (hg : Stored φ s g)
    (d : X × Y ≃ Z) : Stored φ s (glReindex d (glTens (g, (1 : Air J qbar Y)))) :=
  hg.kron_one.reindex d

end Stored

end
end SectionConjecture.LogBound.FullRows
