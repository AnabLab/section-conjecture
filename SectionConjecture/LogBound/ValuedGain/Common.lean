import SectionConjecture.LogBound.Gain.Common
import SectionConjecture.LogBound.ValuedGain.Pull
import SectionConjecture.LogBound.ValuedGain.Difference

/-!
# Read the two present subquotients at the finite place

Equation (22.1) `eq:sign5` for the nonarchimedean cloud. The
same two cuts and the same off-diagonal block as on the complex
side can be used. The proof uses the valued lattice operations
before passing to any real limits.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedGain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open Gain (Cut)
open scoped Classical

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {X Y Z A B X' Y' A' : Frame ι} [ValuedLatticeLaws]

variable (c : Cut X Y A) (e : Cut X' Y' A')

/-- Two operands with independent fills as in (22.1). The first fill may be
absorbed before the shear because the shear fixes vectors on the first side. -/
def pair (x b : ValuedLattice W d X) (y a : ValuedLattice W d X') (D : Mats X X') :
    ValuedLattice W d (X.sum X') :=
  filled (b.merge x c.future) y a e.nonpast D

/-- On the second side, the push of the guard by the readout gives the present. -/
theorem read_guard {y a : ValuedLattice W d X'} (k : y ≤ a) (Q : Mats A A')
    (hQ : ∀ i, Surj (Q i)) :
    (a.guardAlong y e.nonpast).push A (fun i => Q i * e.read i)
      (fun i => (hQ i).mul ((e.surj_m i).mul (e.surj_n i))) =
        (present e y).push A Q hQ := by
  unfold present
  rw [← second e k, ValuedLattice.push_push _ _ _ e.n e.m,
    ValuedLattice.push_push]
  rfl

/-- The difference on the full pair is exactly the increment on the two
present subquotients at a common denominator. -/
theorem gap_pair {x b : ValuedLattice W d X} {y a : ValuedLattice W d X'}
    (h : x ≤ b) (k : y ≤ a) (Q : Mats A A') (hQ : ∀ i, Surj (Q i)) :
    vol (pair c e x b y a (c.block e Q)) - vol (pair c e x b y a 0) =
      gap ((present e y).push A Q hQ) (present c x) := by
  unfold pair
  have fac (i : ι) : c.block e Q i * e.nonpast i = c.embed i * (Q i * e.read i) := by
    rw [Gain.Cut.block, Matrix.mul_assoc, Matrix.mul_assoc, e.read_nonpast]
  rw [gain _ _ _ _ _ c.embed (fun i => Q i * e.read i) c.inj_embed
    (fun i => (hQ i).mul ((e.surj_m i).mul (e.surj_n i))) fac, first c h, read_guard e k]

/-- Shift both the input and the independent fill on the second side by
`-q` to read the call at threshold `q`, with no threshold correction. -/
theorem call_pair {x b : ValuedLattice W d X} {y a : ValuedLattice W d X'}
    (h : x ≤ b) (k : y ≤ a) (Q : Mats A A') (hQ : ∀ i, Surj (Q i)) (q : ℝ) :
    vol (pair c e x b (shift y (-q)) (shift a (-q)) (c.block e Q)) -
      vol (pair c e x b (shift y (-q)) (shift a (-q)) 0) =
      call (present c x) ((present e y).push A Q hQ) q := by
  rw [gap_pair c e h (shift_le_shift_iff.mpr k) Q hQ, call_eq_gap]
  unfold present
  rw [ValuedLattice.pull_shift, ValuedLattice.push_shift, ValuedLattice.push_shift]

end
end SectionConjecture.LogBound.ValuedGain
