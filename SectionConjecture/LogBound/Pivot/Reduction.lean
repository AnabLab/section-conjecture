import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The row change for the two shear signs

Lemma 22.2 (`lem:pivot`), (22.3) (`eq:actionmatrix`).
The original columns already contain the leaf gates. Work over a
possibly noncommutative ring of blocks. The fills are added after
the shear and therefore carry only the last gates.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

variable {R I J Y : Type} [Ring R] [Fintype I] [DecidableEq I]

/-- A designated invertible submatrix of the original columns,
shared by all final changes of the rows. -/
structure Frame (R I J : Type) [Ring R] [Fintype I] [DecidableEq I] where
  A : Matrix I J R
  j : I ↪ J
  Q : (Matrix I I R)ˣ
  selected : A.submatrix id j = Q

namespace Frame

variable (F : Frame R I J)

/-- The equations and outputs before reduction. H gives the last
gates and G gives the shear, which may be trivial. -/
def stack (H G : (Matrix I I R)ˣ) (D : Matrix I Y R) : Matrix I (J ⊕ Y) R :=
  fromCols (G.val * (H.val * F.A)) (H.val * D)

/-- The inverse of the selected columns of the stack. -/
def change (H G : (Matrix I I R)ˣ) : (Matrix I I R)ˣ := F.Q⁻¹ * H⁻¹ * G⁻¹

/-- The reduced blocks of (22.3), before restoring the scores. -/
def reduced (H G : (Matrix I I R)ˣ) (D : Matrix I Y R) : Matrix I (J ⊕ Y) R :=
  fromCols (F.Q.inv * F.A) (F.Q.inv * (H.inv * (G.inv * (H.val * D))))

/-- The negative row is independent of all last gates and permutations. -/
def internal (D : Matrix I Y R) : Matrix I (J ⊕ Y) R :=
  fromCols (F.Q.inv * F.A) (F.Q.inv * D)

private theorem cancel (G : (Matrix I I R)ˣ) {Z : Type} (N : Matrix I Z R) :
    G.inv * (G.val * N) = N := by
  rw [← Matrix.mul_assoc, G.inv_val, Matrix.one_mul]

/-- Apply the row change on both parts of the stack. -/
theorem transform (H G : (Matrix I I R)ˣ) (D : Matrix I Y R) :
    (F.change H G).val * F.stack H G D = F.reduced H G D := by
  change F.Q.inv * H.inv * G.inv * F.stack H G D = _
  simp only [stack, mul_fromCols, Matrix.mul_assoc, cancel, reduced]

/-- The identity shear cancels the last gate even on the fill. -/
theorem minus (H : (Matrix I I R)ˣ) (D : Matrix I Y R) :
    F.reduced H 1 D = F.internal D := by
  change fromCols _ (F.Q.inv * (H.inv * ((1 : Matrix I I R) * (H.val * D)))) = _
  rw [Matrix.one_mul, cancel]
  rfl

/-- The selected columns are identity blocks in both reductions. -/
theorem pivot (H G : (Matrix I I R)ˣ) (D : Matrix I Y R) (i j : I) :
    F.reduced H G D i (.inl (F.j j)) = if i = j then 1 else 0 := by
  rw [reduced, fromCols_apply_inl]
  have h := congrArg (fun M : Matrix I I R => (F.Q.inv * M) i j) F.selected
  simp only [F.Q.inv_val, Matrix.one_apply] at h
  exact h

end Frame

end
end SectionConjecture.LogBound.Pivot
