import SectionConjecture.LogBound.Gain.Fill
import SectionConjecture.LogBound.Gain.Difference

/-!
# The signed window identity at one volume scale

Equation (22.1) `eq:sign5`, before changing the denominator from
the full pair dimension to the dimension of one window. In particular
the formula holds for a surjective transfer between the two present
registers. In the application this transfer is a permutation.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y A X' Y' A' : Frame ι} [Presentation.Sound]

namespace Cut

variable (c : Cut X Y A) (e : Cut X' Y' A')

/-- Read the second present, transfer by `Q`, and include in the first present. -/
def block (Q : Mats A A') : Mats X X' := fun i => c.embed i * (Q i * e.read i)

/-- Two operands with independent fills as in (22.1). The first fill may be
absorbed before the shear because the shear fixes vectors on the first side. -/
def pair (x b : Lat W d X) (y a : Lat W d X') (D : Mats X X') : Lat W d (X.sum X') :=
  filled (b.merge x c.future) y a e.nonpast D

/-- On the second side, the push of the guard by the readout gives the present. -/
theorem read_guard {y a : Lat W d X'} (k : y ≤ a) (Q : Mats A A')
    (hQ : ∀ i, Surj (Q i)) :
    (a.guardAlong y e.nonpast).push A (fun i => Q i * e.read i)
      (fun i => (hQ i).mul ((e.surj_m i).mul (e.surj_n i))) =
        (e.present y).push A Q hQ := by
  unfold present
  rw [← e.second k, Lat.push_push _ _ _ e.n e.m, Lat.push_push]
  rfl

/-- The difference on the full pair is exactly the increment on the two
present subquotients at a common denominator. -/
theorem gap_pair {x b : Lat W d X} {y a : Lat W d X'}
    (h : x ≤ b) (k : y ≤ a) (Q : Mats A A') (hQ : ∀ i, Surj (Q i)) :
    vol (c.pair e x b y a (c.block e Q)) - vol (c.pair e x b y a 0) =
      gap ((e.present y).push A Q hQ) (c.present x) := by
  unfold pair
  have fac (i : ι) : c.block e Q i * e.nonpast i = c.embed i * (Q i * e.read i) := by
    rw [block, Matrix.mul_assoc, Matrix.mul_assoc, e.read_nonpast]
  rw [gain _ _ _ _ _ c.embed (fun i => Q i * e.read i) c.inj_embed
    (fun i => (hQ i).mul ((e.surj_m i).mul (e.surj_n i))) fac, c.first h, e.read_guard k]

/-- Shift both the input and the independent fill on the second side by
`-q` to read the call at threshold `q`, with no threshold correction. -/
theorem call_pair {x b : Lat W d X} {y a : Lat W d X'}
    (h : x ≤ b) (k : y ≤ a) (Q : Mats A A') (hQ : ∀ i, Surj (Q i)) (q : ℝ) :
    vol (c.pair e x b (shift y (-q)) (shift a (-q)) (c.block e Q)) -
      vol (c.pair e x b (shift y (-q)) (shift a (-q)) 0) =
      call (c.present x) ((e.present y).push A Q hQ) q := by
  rw [c.gap_pair e h (shift_le_shift_iff.mpr k) Q hQ, call_eq_gap]
  unfold present
  rw [Lat.pull_shift, Lat.push_shift, Lat.push_shift]

end Cut

end
end SectionConjecture.LogBound.Gain
