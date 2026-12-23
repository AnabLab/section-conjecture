import SectionConjecture.LogBound.WindowPrice.Gates
import SectionConjecture.LogBound.Gain.Identity

/-!
# Read an entire family of thresholds from fixed window data

Lemma 22.2 (`lem:pivot`) and (22.1) `eq:sign5`. The two cells
represent the prescribed subquotients before any threshold is chosen.
The only order tests are upper bounds on the unshifted full operands.
-/

open Matrix

namespace SectionConjecture.LogBound.WindowPrice

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open Output Output.Family Scored

variable {ι α : Type} {W : Env ι} {R : Reg ι} {u v : Term α}

variable [Presentation.Sound]

/-- Geometric data of a single comparison at the complex place.
The unshifted inputs, the upper bounds, the two subquotients and
the transfer of the second present are fixed before the strike. -/
structure Reading (u v : Term α) (p : ℝ) where
  /-- Cloud index type. -/
  ι : Type
  /-- Price, scale and ultrafilter for the common presentation. -/
  W : Env ι
  /-- The full output register of each operand. -/
  R : Reg ι
  /-- Common present register after identifying the second present. -/
  T : ThermalReg W.thermalScale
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
  c : Gain.Cut R.toFrame Y T.toReg.toFrame
  /-- Second window. -/
  e : Gain.Cut R.toFrame Z B
  /-- The transfer on the second present. -/
  Q : Mats T.toReg.toFrame B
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
  /-- First cell in the present register. -/
  x : Cell W T
  /-- Transferred second cell in the present register. -/
  y : Cell W T
  /-- Value of the first cell on the same cloud. -/
  hx : x.val = (c.present (operand S L false u)).rescale (Gain.fits dim)
  /-- Value of the second cell on the same cloud. -/
  hy : y.val = ((e.present (operand S L true v)).push _ Q onto).rescale (Gain.fits dim)

namespace Reading

variable {p : ℝ} (a : Reading u v p)

/-- Actual shear on the full registers. -/
def block : Mats a.R.toFrame a.R.toFrame := a.c.block a.e a.Q

/-- The raw increment at a threshold in full volume units. -/
def increment (q : ℝ) := vol (a.x ⊔ shift a.y (-q)) - vol a.x

/-- Equation (22.1) applied directly to the independent images of
the actual scored family. No cell on the doubled register is needed. -/
theorem image (q : ℝ) :
    algebraMap ℝ (RealGerm a.W.U) (a.increment q) =
      algebraMap ℝ (RealGerm a.W.U) (2 * p) *
        (vol ((strike a.S q).independent a.L a.block).lat -
          vol ((strike a.S q).independent a.L 0).lat) := by
  rw [volume_strike a.S a.L a.c a.e a.aligned, volume_strike a.S a.L a.c a.e a.aligned]
  exact Gain.Cut.signed_cells a.e a.c (operand_le a.S a.L a.left)
    (operand_le a.S a.L a.right) a.Q a.onto q a.dim a.x a.y a.hx a.hy

end Reading

end
end SectionConjecture.LogBound.WindowPrice
