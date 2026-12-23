import SectionConjecture.LogBound.Realization.Format
import SectionConjecture.LogBound.Realization.Measured
import SectionConjecture.LogBound.MeasuredFlags.JointReadings

/-!
# Actual labelled registers on a given sequence of scales

Lemma 17.1 (`lem:table`) and Theorem 19.1 (`thm:pair5`).
Separate the lists and widths, fixed before the reading time,
from the actual registers at each scale. Use the same diagram in
the rank tests, the short translations and the observations.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open Flags DigitBlocks ScalarCopy MeasuredFlags Active Active.Stage

/-- The two labelled lists. The common levels come from the
coefficients before the choice of a request or its hyperplane. -/
structure Wires (F : Bands) (ε : ℝ) (h d : ℕ) (w : ℕ → ℕ) where
  P : ℕ → Coefficients h d
  a : ℕ → Registers
  [mainA : ∀ k, Alphabet ((F.diagram ε P).A k)]
  [mainB : ∀ k, Alphabet ((F.diagram ε P).B k)]
  [arcA : ∀ k, Alphabet (a k).A]
  [arcB : ∀ k, Alphabet (a k).B]
  b : Labels (fun j => ((F.diagram ε P).r (w j)).f) F.common.extra F.common.shared
  e : Labels (fun j => (a (w j)).f) F.arc.extra F.arc.shared

namespace Wires

variable {F : Bands} {ε : ℝ} {h d : ℕ} {u w : ℕ → ℕ} {l : Filter ℕ}
variable (K : Wires F ε h d w)

/-- The two fits for this survey in arithmetic units. -/
def Fits (u : ℕ → ℕ) (l : Filter ℕ) : Prop :=
  ScalarCopy.Fits K.b.region u l F.common.width ∧
  ScalarCopy.Fits K.e.region u l F.arc.width

/-- The length needed for short translation in each slot. -/
def Short (u : ℕ → ℕ) (l : Filter ℕ) : Prop :=
  ∀ᶠ j in l, ∀ ν : Request h d, ∀ i,
    ((K.P (w j)).layout (F.common.levels ε) ν).display.width i ≤
      ⌊ε * Real.logb 2 (u j)⌋₊

/-- The estimates also give the bounds needed for the chart caps. -/
theorem bounds (hε : 0 < ε) (fit : K.Fits u l)
    (sq : ∀ j, u j = w j ^ 2) (hw : Tendsto w l atTop) :
    K.b.Depth w l F.common.power ∧ K.e.Depth w l F.arc.power ∧
    Orders (F.diagram ε K.P).A (F.diagram ε K.P).B w l F.exponent ∧
    Orders (fun k => (K.a k).A) (fun k => (K.a k).B) w l F.exponent ∧ K.Short u l :=
  F.bounds (P := K.P) (a := K.a) K.b K.e hε fit.1 fit.2 (.of_forall sq) hw

end Wires

end
end SectionConjecture.LogBound.Realization
