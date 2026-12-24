import SectionConjecture.LogBound.PhysicalWindows.Active
import SectionConjecture.LogBound.FrequencySlots.Last

/-!
# The arc point on the full retained rack

Lemma 21.5 and the H comparison in Theorem 22.3. Include
the path permutation and both terminal Taylor operations at
the same sample, before measuring any displacement.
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

open Schanuel.Circuit SmallSpaces
variable [OperatorBounds] {β : ChargeScale ι} (s : ι → Side)
    (p : ∀ j, NonarchimedeanPrice ℂ (β.t j))

local notation "W" => β.envₚ s p

variable {a s p}

/-- The actual permutation at the input, extended passively. -/
theorem initial (v : ∀ j, Paths (a.data j) h d) (z : (family a m).space W) :
    place a m s p ((Cloud.input (paths m v) W).act z) =
      ((Cloud.input v W).passive (rack m)).act (place a m s p z) := by
  refine WindowReindex.passive s p (rack m) (order a m) (Cloud.input (paths m v) W)
    (Cloud.input v W) ?_ z
  refine .of_forall fun j => ?_
  exact WindowReindex.perm (N := a.sweep.modes j) (paths m v j).input (v j).input
    (inputs m v j)

/-- The two corrections act in the actual order of the modes. -/
theorem terminal (z : (family a m).space W) :
    place a m s p (((family a m).sweep.gate W).act z) =
      ((a.sweep.gate W).passive (rack m)).act (place a m s p z) := by
  refine WindowReindex.passive s p (rack m) (order a m) ((family a m).sweep.gate W)
    (a.sweep.gate W) ?_ z
  refine .of_forall fun j => ?_
  exact FrequencySlots.operator (a.data j).run.act (a.data j).final (m j)
    (a.first j) (a.second j)

/-- The complete last gate for the first operand at H. -/
def last (v : ∀ j, Paths (a.data j) h d) (hc : OrderedBounds.Fits W a.cost) :=
  WindowReindex.product (a.sweep.gate W)
    (WindowReindex.product (Cloud.arcGate hc) (Cloud.input v W))

/-- The H test uses this full arc endpoint, including the
corrections even when no reference is tapped. -/
theorem finish (v : ∀ j, Paths (a.data j) h d) (hc : OrderedBounds.Fits W a.cost)
    (z : (family a m).space W) :
    place a m s p (Cloud.arcPoint (paths m v) (fits m hc) z) =
      ((last v hc).passive (rack m)).act (place a m s p z) := by
  rw [last, WindowReindex.passive_product, WindowReindex.passive_product,
    Cloud.arcPoint, terminal, arc, initial]

end
end SectionConjecture.LogBound.PhysicalWindows
