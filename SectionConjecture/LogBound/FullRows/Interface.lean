import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Comparison
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction

/-!
# Gates over the algebraic numbers, stored over a number field

The common interface for the leaf gates of the full rows (22.3)
(manuscript/trchoice.tex §23.1, items 1–4). All coefficients, including the
roots used in their expansions, lie in a number field fixed at `k`
(trchoice.tex l.25–28).

A gate is built over `qbar`, as a unit of matrices of Puiseux series
(openai/math `Air`). It is *stored* over a number field `K`, via
`φ : K →+* qbar`, when the gate and its inverse have all coefficients in
`φ K` and the descended unit carries the coefficient budget `s`. This
follows the pattern of openai/math `CompositeHeights.Rig.Store`.

Each kind of gate is built in its own variables and on its own ports. They
are combined in the rows by renaming the variables (`GrowthBudget.Full.rename`)
and reindexing the ports (`GrowthBudget.Full.reindex`, `Full.kron`).
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux

variable {J K X : Type} [Field K] [NumberField K] [Fintype J] [Fintype X] [DecidableEq X]
  {e : J → ℕ+}

/-- A gate over `qbar` stored over the number field `K` through `φ`, with
coefficient budget `s` for the descended gate and its inverse. -/
structure Stored (φ : K →+* qbar) (s : GrowthBudget K e) (g : Air J qbar X) : Prop where
  on : OnM φ g.val
  on_inv : OnM φ (g⁻¹).val
  carries : s.Carries (downU φ g)

namespace Stored

variable {φ : K →+* qbar} {s : GrowthBudget K e} {g : Air J qbar X}

/-- The descended gate gives back the original gate. -/
theorem upU_downU (h : Stored φ s g) : upU φ (downU φ g) = g := by
  obtain ⟨u, hu⟩ := mem_range_upU φ g h.on h.on_inv
  rw [← hu, downU_up]

/-- A gate defined over `K` is stored over `K`. -/
theorem of_carries {u : Air J K X} (hu : s.Carries u) : Stored φ s (upU φ u) where
  on := by rw [upU_val]; exact onM_up φ _
  on_inv := by rw [← map_inv, upU_val]; exact onM_up φ _
  carries := by rwa [downU_up]

/-- A larger budget also works. -/
theorem up {t : GrowthBudget K e} (h : Stored φ s g) (le : s ≤ t) : Stored φ t g :=
  ⟨h.on, h.on_inv, h.carries.up le⟩

end Stored

end
end SectionConjecture.LogBound.FullRows
