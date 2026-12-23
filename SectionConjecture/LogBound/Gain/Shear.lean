import SectionConjecture.LogBound.Gain.Pull

/-!
# Remove the shear before testing the second fill

The upper triangular block in (22.1) `eq:sign5` preserves the volume
of the pair at the common scale. Applying its inverse to the independent
second fill gives two conditions, one on each input.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.Analysis
open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z A B : Frame ι}

/-- The upper triangular change of rows in (22.1). -/
def upper (D : Mats X Y) : Mats (X.sum Y) (X.sum Y) := fun i => fromBlocks 1 (D i) 0 1

/-- Negating the off-diagonal block gives a right inverse. -/
theorem upper_right (D : Mats X Y) (i : ι) :
    upper D i * upper (-D) i = 1 := by
  simp [upper, fromBlocks_multiply, fromBlocks_one]

/-- Negating the off-diagonal block also gives a left inverse. -/
theorem upper_left (D : Mats X Y) (i : ι) :
    upper (-D) i * upper D i = 1 := by
  simpa only [neg_neg] using upper_right (-D) i

/-- The shear acts surjectively on the full pair of coordinates. -/
theorem upper_surj (D : Mats X Y) (i : ι) : Surj (upper D i) :=
  Surj.of_right (upper_right D i)

variable [Presentation.Sound]

/-- Independently generated inputs, followed by the shear. -/
def moved (x : Lat W d X) (y : Lat W d Y) (D : Mats X Y) : Lat W d (X.sum Y) :=
  (x.sum y).push _ (upper D) (upper_surj D)

/-- No determinant charge is incurred by the shear. -/
theorem vol_moved (x : Lat W d X) (y : Lat W d Y) (D : Mats X Y) :
    vol (moved x y D) = vol (x.sum y) := by
  rw [moved, Lat.vol_gl]
  have h : ∀ i, (upper D i).det = 1 := by
    intro i
    simp [upper]
  simp [h, trim_zero]

/-- Testing an arrow into the sheared pair amounts to undoing the shear. -/
theorem arrow_moved (u : Lat W d A) (x : Lat W d X) (y : Lat W d Y)
    (D : Mats X Y) (M : Mats (X.sum Y) A) :
    u.Arrow (moved x y D) M ↔ u.Arrow (x.sum y) (fun i => upper (-D) i * M i) := by
  have h : (moved x y D).Arrow (x.sum y) (upper (-D)) := by
    rw [moved, Lat.push_arrow]
    exact (x.sum y).arrow_one.congr (Eventually.of_forall fun i => (upper_left D i).symm)
  refine ⟨fun j => h.comp j, fun j => ?_⟩
  apply (((x.sum y).arrow_push _ (upper D) (upper_surj D)).comp j).congr
  exact Eventually.of_forall fun i => by rw [← Matrix.mul_assoc, upper_right, Matrix.one_mul]

/-- The second fill after undoing the shear tests both the original second component
and its image in the first. The minus sign disappears by negating an arrow. -/
theorem arrow_fill (u : Lat W d A) (x : Lat W d X) (y : Lat W d Y)
    (D : Mats X Y) (N : Mats Y A) :
    u.Arrow (moved x y D) (fun i => fromRows 0 (N i)) ↔
      u.Arrow y N ∧ u.Arrow x (fun i => D i * N i) := by
  rw [arrow_moved]
  have h : (fun i => upper (-D) i * fromRows 0 (N i)) =
      (fun i => fromRows (-(D i * N i)) (N i)) := by
    funext i
    simp [upper, fromBlocks_mul_fromRows]
  rw [h, Lat.arrow_rows]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨b, a.neg.congr (Eventually.of_forall fun i => neg_neg _)⟩
  · rintro ⟨a, b⟩
    exact ⟨b.neg, a⟩

/-- The guard of the second fill in (22.1) is the successive guard of its two components. -/
theorem guard_moved (b : Lat W d A) (x : Lat W d X) (y : Lat W d Y)
    (D : Mats X Y) (N : Mats Y A) :
    b.guardAlong (moved x y D) (fun i => fromRows 0 (N i)) =
      (b.guardAlong y N).guardAlong x (fun i => D i * N i) := by
  apply eq_of_forall_le_iff
  intro u
  rw [Lat.le_guardAlong, Lat.le_guardAlong, Lat.le_guardAlong, arrow_fill, and_assoc]

end
end SectionConjecture.LogBound.Gain
