import SectionConjecture.LogBound.ValuedWindow.Gates
import SectionConjecture.LogBound.ValuedGain.Identity

/-!
# The two present operands at the finite place

Lemma 22.2 (`lem:pivot`), equation (22.1) `eq:sign5`.
We read the two present subquotients in the origin component.
The upper bounds on the full operands precede the choice of
threshold.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedWindow

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Output (pair)
open Output.Family (weight)
open ValuedOutput Scored
open WindowPrice (Gates gate gate_surj weight_bump)

variable [HasFullValueGroup]

variable {ι α : Type} {W : ValuedEnvironment ι} {R : Reg ι} {u v : Term α}

variable [ValuedLatticeLaws]

/-- Geometric data of a single comparison at the finite place.
The unshifted inputs, the upper bounds, the two subquotients and
the transfer of the second present are fixed before the strike. -/
structure Reading (u v : Term α) (p : ℝ) where
  /-- Cloud index type. -/
  ι : Type
  /-- Price, scale and ultrafilter for the common presentation. -/
  W : ValuedEnvironment ι
  /-- The full output register of each operand. -/
  R : Reg ι
  /-- Common present register after identifying the second present. -/
  T : Reg ι
  /-- Intermediate frames and the original second present. -/
  Y : Presentation.Frame ι
  /-- The second nonpast. -/
  Z : Presentation.Frame ι
  /-- The second present before transfer. -/
  B : Presentation.Frame ι
  /-- The two unshifted terms on a common bank. -/
  S : Family W R u v
  /-- Restored last gates. -/
  L : Gates R
  /-- First window. -/
  c : Gain.Cut R.toFrame Y T.toFrame
  /-- Second window. -/
  e : Gain.Cut R.toFrame Z B
  /-- The transfer on the second present. -/
  Q : Mats T.toFrame B
  /-- Only surjectivity of the transfer is needed. -/
  onto : ∀ i, Surj (Q i)
  /-- The fill projectors pass through their respective last gates. -/
  aligned : Aligned S L c e
  /-- Relative size of the paired register and one window. -/
  dim : ∀ᶠ i in W.U, (pair R).bulk i / T.bulk i = 2 * p
  /-- Original left upper bound of Lemma 22.1. -/
  left : (S.series.nested u).lat ≤ (S.base false).lat
  /-- Original right upper bound of Lemma 22.1. -/
  right : (S.series.nested v).lat ≤ (S.base true).lat
  /-- First point in the present register. -/
  x : ValuedOriginComponent W T
  /-- Transferred second point in the present register. -/
  y : ValuedOriginComponent W T
  /-- Value of the first point on the same cloud. -/
  hx : x.val = (ValuedGain.present c (operand S L false u)).rescale (ValuedGain.fits dim)
  /-- Value of the second point on the same cloud. -/
  hy : y.val =
    ((ValuedGain.present e (operand S L true v)).push _ Q onto).rescale (ValuedGain.fits dim)

namespace Reading

variable {p : ℝ} (a : Reading u v p)

/-- Actual shear on the full registers. -/
def block : Mats a.R.toFrame a.R.toFrame := a.c.block a.e a.Q

/-- The raw increment at a threshold in full volume units. -/
def increment (q : ℝ) := vol (a.x ⊔ shift a.y (-q)) - vol a.x

/-- Equation (22.1) applied directly to the independent images of
the actual scored family. No point on the doubled register is needed. -/
theorem image (q : ℝ) :
    algebraMap ℝ (RealGerm a.W.U) (a.increment q) =
      algebraMap ℝ (RealGerm a.W.U) (2 * p) *
        (vol ((strike a.S q).independent a.L a.block).lat -
          vol ((strike a.S q).independent a.L 0).lat) := by
  rw [volume_strike a.S a.L a.c a.e a.aligned, volume_strike a.S a.L a.c a.e a.aligned]
  exact ValuedGain.signed_components a.e a.c (operand_le a.S a.L a.left)
    (operand_le a.S a.L a.right) a.Q a.onto q a.dim a.x a.y a.hx a.hy

end Reading

end
end SectionConjecture.LogBound.ValuedWindow
