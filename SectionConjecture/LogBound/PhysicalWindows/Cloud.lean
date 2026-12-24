import SectionConjecture.LogBound.FrequencySlots.Marked
import SectionConjecture.LogBound.EndpointFlags.Position
import SectionConjecture.LogBound.WindowReindex.Product

/-!
# Marked paths after selecting one present

Lemmas 21.4 and 21.5. Keeping a frequency label changes the
order of the active registers. All marks, path identities and
costs remain the same.
-/

namespace SectionConjecture.LogBound.PhysicalWindows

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

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

variable {ι : Type} (a : Cloud b K C i ι) (m : ι → ℕ)
    [∀ j, NeZero (m j)]

/-- Insert the actual retained frequency in the list of labels
of one endpoint calculation. -/
def family : Cloud b K C i ι where
  data j := marked (a.data j) ⟨m j, NeZero.pos _⟩
  first := a.first
  second := a.second

/-- The order for the frequency contraction has the retained
coordinate to the left of all active and Taylor coordinates. -/
def order (j : ι) :
    ((family a m).labels.prod (family a m).sweep.modes) j ≃
      ((rack m).prod (a.labels.prod a.sweep.modes)) j :=
  Equiv.prodAssoc (Fin (m j)) _ _

/-- Literal equality of the costs, even for growing racks. -/
theorem cost : (family a m).cost = a.cost :=
  funext fun j => total_eq (a.data j) ⟨m j, NeZero.pos _⟩

variable {a}

/-- Pair exactly the same markings on the same pages. -/
def paths (v : ∀ j, Paths (a.data j) h d) (j : ι) :
    Paths ((family a m).data j) h d :=
  { v j with }

/-- The input relabelling does not change the frequency. -/
theorem inputs (v : ∀ j, Paths (a.data j) h d) (j : ι) (x : Fin (m j))
    (y : (a.data j).run.labels) :
    (paths m v j).input (x, y) = (x, (v j).input y) := by rfl

end
end SectionConjecture.LogBound.PhysicalWindows
