import SectionConjecture.LogBound.Gain.Common

/-!
# The four independent inputs to the filled pair

Equation (22.1) `eq:sign5`. This identifies the two successive
fills with the image of the two operands and two independent bounds.
In particular the first fill may be absorbed before the shear.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open OAI.Analysis
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z A B X' Y' A' : Frame ι} [Presentation.Sound]

namespace Cut

variable (c : Cut X Y A) (e : Cut X' Y' A')
variable (x b : Lat W d X) (y a : Lat W d X') (D : Mats X X')

/-- The four columns of the filled output. The shear acts on the second
operand only, and neither independent fill reaches the first present. -/
theorem pair_le (z : Lat W d (X.sum X')) :
    c.pair e x b y a D ≤ z ↔
      (x.Arrow z (fun _ => fromRows 1 0) ∧ y.Arrow z (fun i => fromRows (D i) 1)) ∧
      (b.Arrow z (fun i => fromRows (c.future i) 0) ∧
        a.Arrow z (fun i => fromRows 0 (e.nonpast i))) := by
  rw [pair, filled, moved, Lat.merge_le, Lat.push_le]
  unfold upper
  simp only [← fromCols_fromRows_eq_fromBlocks, Lat.arrow_cols, Lat.merge_arrow,
    fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  tauto

/-- Map on independent operands and independent bounds before reindexing. -/
def action : Mats (X.sum X') ((X.sum X').sum (X.sum X')) := fun i =>
  fromCols (upper D i) (fromBlocks (c.future i) 0 0 (e.nonpast i))

omit [Presentation.Sound] in
/-- The shear is invertible on the first two inputs. -/
theorem action_surj (i : ι) : Surj (c.action e D i) := by
  intro z
  obtain ⟨v, hv⟩ := upper_surj D i z
  exact ⟨Sum.elim v 0, by rw [action, fromCols_mulVec_sumElim, hv, mulVec_zero, add_zero]⟩

/-- The successive merge construction is exactly the full image used in (22.1). -/
theorem action_eq :
    ((x.sum y).sum (b.sum a)).push _ (c.action e D) (c.action_surj e D) =
      c.pair e x b y a D := by
  apply eq_of_forall_ge_iff
  intro z
  rw [pair_le, Lat.push_le]
  unfold action upper
  simp only [← fromCols_fromRows_eq_fromBlocks, Lat.arrow_cols]

end Cut

end
end SectionConjecture.LogBound.Gain
