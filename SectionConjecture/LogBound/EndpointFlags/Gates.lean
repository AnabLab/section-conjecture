import SectionConjecture.LogBound.EndpointFlags.Compare
import SectionConjecture.LogBound.OrderedBounds.Budget

/-!
# The actual gates in a cloud of paired steps

Theorem 19.1 (`thm:pair5`), part (2). Build both
isometries using the costs of the same original endpoints
and the same cutoffs.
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
variable (a : Cloud b K C i ι)

/-- The log cost per cloud index. It involves neither of the
two marking choices. -/
def cost (k : ι) := OrderedBounds.total (a.data k).steps

/-- Bounded centres and scaled Taylor length suffice. -/
theorem fits {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ᶠ k in W.U, OrderedBounds.peak (a.data k).steps ≤ B)
    (ht : OrderedBounds.Fits W (fun k => (OrderedBounds.slots (a.data k).steps : ℝ))) :
    OrderedBounds.Fits W a.cost :=
  OrderedBounds.fits (fun k => (a.data k).steps) hb h ht

/-- Control both actual matrices at each index, without
discarding any modes. -/
theorem bounded (k : ι) :
    OrderedBounds.Bound (a.data k).run.common (a.cost k) ∧
      OrderedBounds.Bound (a.data k).run.arc (a.cost k) :=
  OrderedBounds.products _ (IntegralFrames.tame _ (a.data k).final.odd) (a.data k).steps

variable {a} (hc : OrderedBounds.Fits W a.cost)

/-- Install the common product including the identity on the
two final mode factors. -/
def commonGate : ValuedAction.Gate W (a.labels.prod a.sweep.modes) :=
  OrderedBounds.install (R := a.labels) a.sweep.modes
    (fun k => (a.data k).run.common) (fun k => (a.bounded k).1) hc

/-- The arc product has the same cost on the same register. -/
def arcGate : ValuedAction.Gate W (a.labels.prod a.sweep.modes) :=
  OrderedBounds.install (R := a.labels) a.sweep.modes
    (fun k => (a.data k).run.arc) (fun k => (a.bounded k).2) hc

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags
