import SectionConjecture.LogBound.PhysicalWindows.Reference
import SectionConjecture.LogBound.WindowErrors.First

/-!
# A finite receiver row with the marked positions

Section 22 after Lemma 22.1. One row, including its final
Taylor registers, paired paths and true gated input, precedes
the window selection. It can be used at any of the five tests.
-/

namespace SectionConjecture.LogBound.MarkedWindows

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

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing

variable [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

local notation "W" => β.envₚ s p

/-- A whole marked row before choosing any of the tests. -/
structure Row (b : RegisterMatch.Layout Z S I d₀) (K : Region)
    (C : b.shape.Code) (i : S.Q) (h d P : ℕ) [NeZero P]
    (V : ValuedEnvironment ι) (X : Type) [PseudoMetricSpace X] where
  run : Cloud b K C i ι
  paths : ∀ j, Paths (run.data j) h d
  cost : OrderedBounds.Fits V run.cost
  m : ι → ℕ
  [ne : ∀ j, NeZero (m j)]
  seed : ValuedOriginComponent V ((belt P m).prod (active run))
  chart : Fin P → (family run m).space V ≃ᵢ X

namespace Row
attribute [local instance] ne
variable (a : Row b K C i h d P (β.envₚ s p) X)

/-- The row as a family of marked positions. -/
def position (k : Fin P) : Position b K C i h d W X :=
  sample a.m a.paths a.cost a.seed a.chart k

/-- The true two operands at this marking are compared to the
compiled terms on this full space. -/
abbrev full := ValuedOriginComponent W ((belt P a.m).prod (active a.run))

/-- One program for the entire marking. The final relabelling
of the reference is applied only on the present. -/
structure Program {α : Type} (u v : Term α) where
  code : ValuedReading.Compiled W ((belt P a.m).prod (active a.run)) u v
  reset : Gate W (active a.run)
  last : Gate W (active a.run)
  transfer : Gate W (active a.run)

end Row

end
end SectionConjecture.LogBound.MarkedWindows
