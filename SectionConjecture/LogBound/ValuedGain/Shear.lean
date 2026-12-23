import SectionConjecture.LogBound.Gain.Shear
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.LatticeOperations

/-!
# Undo the shear on a valued lattice

For (22.1) `eq:sign5` at the finite place the determinant term
is the logarithm of the valuation of the determinant. It vanishes
even on a nonunit shear parameter. We test the second fill using
the explicit inverse from the complex calculation.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedGain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {X Y Z A B X' Y' A' : Frame ι} [ValuedLatticeLaws]

open Gain (upper upper_right upper_left upper_surj)

/-- Independently generated inputs, followed by the shear. -/
def moved (x : ValuedLattice W d X) (y : ValuedLattice W d Y) (D : Mats X Y)
    : ValuedLattice W d (X.sum Y) :=
  (x.sum y).push _ (upper D) (upper_surj D)

/-- No determinant charge is incurred by the shear. -/
theorem vol_moved (x : ValuedLattice W d X) (y : ValuedLattice W d Y) (D : Mats X Y) :
    vol (moved x y D) = vol (x.sum y) := by
  rw [moved, ValuedLattice.vol_gl]
  have h : ∀ i, (upper D i).det = 1 := by
    intro i
    simp [upper]
  simp [h, trim_zero]

/-- Testing an arrow into the sheared pair amounts to undoing the shear. -/
theorem arrow_moved (u : ValuedLattice W d A) (x : ValuedLattice W d X) (y : ValuedLattice W d Y)
    (D : Mats X Y) (M : Mats (X.sum Y) A) :
    u.Arrow (moved x y D) M ↔ u.Arrow (x.sum y) (fun i => upper (-D) i * M i) := by
  have h : (moved x y D).Arrow (x.sum y) (upper (-D)) := by
    rw [moved, ValuedLattice.push_arrow]
    exact (x.sum y).arrow_one.congr (Eventually.of_forall fun i => (upper_left D i).symm)
  refine ⟨fun j => h.comp j, fun j => ?_⟩
  apply (((x.sum y).arrow_push _ (upper D) (upper_surj D)).comp j).congr
  exact Eventually.of_forall fun i => by rw [← Matrix.mul_assoc, upper_right, Matrix.one_mul]

/-- The second fill after undoing the shear tests both the original second component
and its image in the first. The minus sign disappears by negating an arrow. -/
theorem arrow_fill (u : ValuedLattice W d A) (x : ValuedLattice W d X) (y : ValuedLattice W d Y)
    (D : Mats X Y) (N : Mats Y A) :
    u.Arrow (moved x y D) (fun i => fromRows 0 (N i)) ↔
      u.Arrow y N ∧ u.Arrow x (fun i => D i * N i) := by
  rw [arrow_moved]
  have h : (fun i => upper (-D) i * fromRows 0 (N i)) =
      (fun i => fromRows (-(D i * N i)) (N i)) := by
    funext i
    simp [upper, fromBlocks_mul_fromRows]
  rw [h, ValuedLattice.arrow_rows]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨b, a.neg.congr (Eventually.of_forall fun i => neg_neg _)⟩
  · rintro ⟨a, b⟩
    exact ⟨b.neg, a⟩

/-- The guard of the second fill in (22.1) is the successive guard of its two components. -/
theorem guard_moved (b : ValuedLattice W d A) (x : ValuedLattice W d X) (y : ValuedLattice W d Y)
    (D : Mats X Y) (N : Mats Y A) :
    b.guardAlong (moved x y D) (fun i => fromRows 0 (N i)) =
      (b.guardAlong y N).guardAlong x (fun i => D i * N i) := by
  apply eq_of_forall_le_iff
  intro u
  rw [ValuedLattice.le_guardAlong, ValuedLattice.le_guardAlong,
    ValuedLattice.le_guardAlong, arrow_fill, and_assoc]

end
end SectionConjecture.LogBound.ValuedGain
