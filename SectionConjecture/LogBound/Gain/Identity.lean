import SectionConjecture.LogBound.Gain.Scale
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell

/-!
# The signed volume identity on a complex cloud

Equation (22.1) `eq:sign5` and the addendum, Proposition `prop:221`.
The integer number of windows is fixed before passing to the cloud.
We express the geometric outputs by the two successive independent
fills. Both sides are first compared as germs. The real identity needs
cell representatives only for the two window operands.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open OAI.Analysis
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y A X' Y' A' : Frame ι} [Presentation.Sound]

namespace Cut

variable (c : Cut X Y A) (e : Cut X' Y' A')
variable {x b : Lat W d X} {y a : Lat W d X'} {z : Bulk ι} {p : ℝ}

/-- Equation (22.1) with the full pair measured at scale `d` and the present
subquotients measured at scale `z`. The factor is forced by their dimensions. -/
theorem signed (h : x ≤ b) (k : y ≤ a) (Q : Mats A A') (hQ : ∀ i, Surj (Q i))
    (q : ℝ) (dim : ∀ᶠ i in W.U, d i / z i = 2 * p) :
    call ((c.present x).rescale (fits dim)) (((e.present y).push A Q hQ).rescale (fits dim)) q =
      algebraMap ℝ (RealGerm W.U) (2 * p) *
        (vol (c.pair e x b (shift y (-q)) (shift a (-q)) (c.block e Q)) -
          vol (c.pair e x b (shift y (-q)) (shift a (-q)) 0)) := by
  rw [call_scale dim, c.call_pair e h k Q hQ]

/-- For actual cells in the present register, (22.1) reads their real
directed increment from the two filled volumes in the ordered germ. -/
theorem signed_cells {R : ThermalReg W.thermalScale} (j : Cut X Y R.toReg.toFrame)
    (h : x ≤ b) (k : y ≤ a) (Q : Mats R.toReg.toFrame A') (hQ : ∀ i, Surj (Q i)) (q : ℝ)
    (dim : ∀ᶠ i in W.U, d i / R.bulk i = 2 * p)
    (v w : Cell W R) (hv : v.val = (j.present x).rescale (fits dim))
    (hw : w.val = ((e.present y).push _ Q hQ).rescale (fits dim)) :
    algebraMap ℝ (RealGerm W.U) (vol (v ⊔ shift w (-q)) - vol v) =
      algebraMap ℝ (RealGerm W.U) (2 * p) *
        (vol (j.pair e x b (shift y (-q)) (shift a (-q)) (j.block e Q)) -
          vol (j.pair e x b (shift y (-q)) (shift a (-q)) 0)) := by
  rw [sup_comm, ← gap, ← call_eq_gap, ← liftH_ht W.U, Cell.liftH_call, hv, hw]
  exact j.signed e h k Q hQ q dim

end Cut

end
end SectionConjecture.LogBound.Gain
