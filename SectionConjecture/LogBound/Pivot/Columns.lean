import SectionConjecture.LogBound.Pivot.Reduction
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Select the scalar pivot once

Lemma 22.2 (`lem:pivot`). The columns are chosen for C
over its field of definition. Transport the inverse itself, so the
same minor is used in every evaluation.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I]

namespace Frame

/-- Select the columns of a scalar matrix surjecting onto the block
labels. This does not use a choice of a place. -/
theorem select {K : Type} [Field K] [Fintype J] (C : Matrix I J K)
    (hs : Function.Surjective C.mulVec) : ∃ F : Frame K I J, F.A = C := by
  obtain ⟨j, hj⟩ := C.exists_independent_cols (C.surjective_mulVec_iff_rank.mp hs).ge
  have hu : IsUnit (C.submatrix id j) := Matrix.linearIndependent_cols_iff_isUnit.mp hj
  exact ⟨⟨C, j, hu.unit, hu.unit_spec.symm⟩, rfl⟩

variable {K L : Type} [Ring K] [Ring L]

/-- Keep the chosen column map through any change of scalars. -/
def map (F : Frame K I J) (f : K →+* L) : Frame L I J where
  A := F.A.map f
  j := F.j
  Q := Units.map f.mapMatrix.toMonoidHom F.Q
  selected := by
    change (F.A.submatrix id F.j).map f = F.Q.val.map f
    rw [F.selected]

/-- The inverse at the new place is the image of the original inverse. -/
theorem map_inverse (F : Frame K I J) (f : K →+* L) :
    (F.map f).Q.inv = F.Q.inv.map f := rfl

end Frame

end
end SectionConjecture.LogBound.Pivot
