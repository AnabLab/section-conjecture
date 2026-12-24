import SectionConjecture.LogBound.EndpointFlags.Gates

/-!
# The same input point on both calculations

Theorem 19.1 (`thm:pair5`), part (2). Write the arc
point before and after its two terminal gates. This uses
the moving change on the input before all scalar steps.
-/

namespace SectionConjecture.LogBound.EndpointFlags

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type} {W : ValuedEnvironment ι}

namespace Cloud
variable {a : Cloud b K C i ι}
    (v : ∀ k, Paths (a.data k) h d)

/-- The complete label space including all the Taylor modes. -/
abbrev space (a : Cloud b K C i ι) (W : ValuedEnvironment ι) :=
  ValuedOriginComponent W (a.labels.prod a.sweep.modes)

/-- Initial change, acting only on moving labels. -/
def input (W : ValuedEnvironment ι) :=
  TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).input)

/-- Joint change of moving and scalar labels. -/
def shared (W : ValuedEnvironment ι) :=
  TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).output)

variable [ValuedLatticeLaws] (hc : OrderedBounds.Fits W a.cost)

/-- The actual point on the common list. -/
def commonPoint (z : a.space W) : a.space W :=
  (commonGate hc).act z

/-- The actual full point on the arc, with both terminal
operators included. This point is used for H as well. -/
def arcPoint (z : a.space W) : a.space W :=
  (a.sweep.gate W).act ((arcGate hc).act ((input v W).act z))

/-- Before the terminal pair, the moving and scalar changes
commute with the two ordered products exactly. -/
theorem joint (z : a.space W) :
    (arcGate hc).act ((input v W).act z) = (shared v W).act (commonPoint hc z) :=
  TapChanges.square (Eventually.of_forall (square v W)) z

/-- Compose the same isometry for every reference. -/
theorem compose (z : a.space W) :
    (a.sweep.gate W).act ((shared v W).act (commonPoint hc z)) = arcPoint v hc z := by
  rw [arcPoint, joint]

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags
