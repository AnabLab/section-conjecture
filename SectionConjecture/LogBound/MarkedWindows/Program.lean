import SectionConjecture.LogBound.MarkedWindows.Row

/-!
# The two true operands before the last gates

Section 22 and §23.8. Remove the same gates as in the finite
instructions, including the reference transfer only on the present.
Restore them on the exact inputs without losing precision.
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

namespace Row

attribute [local instance] ne
variable {α : Type} {u v : Term α}
    {a : Row b K C i h d P (β.envₚ s p) X} (A : a.Program u v)
    (j : Test)


/-- The action of a gate and its actual inverse cancel, with
no bound on the point. -/
theorem cancel {V : ValuedEnvironment ι} {R : Reg ι} (D : Gate V R)
    (z : ValuedOriginComponent V R) : D.act (D.inverse.act z) = z := by
  apply Component.ext
  rw [Gate.value, Gate.value, ValuedLattice.push_push]
  exact (ValuedLattice.push_congr z.val (.of_forall D.right)).trans z.val.push_one

namespace Program

/-- The first gate includes the position-specific reset. The
permutation from the second output into the first is used only
at the present. -/
def receiver : WindowErrors.Local u v P where
  ι := ι
  «W» := W
  X := active a.run
  m := a.m
  A := A.code
  T
    | false => WindowReindex.product (leftGate a.paths a.cost j) A.reset
    | true => A.last
  Q _ := A.transfer.passive (rack a.m)

/-- The first input before returning to the marked coordinates. -/
def left : a.full :=
  (A.reset.passive (belt P a.m)).inverse.act a.seed

/-- The actual right input before the last gates. Here y is the
reference at the required temperatures, in physical coordinates. -/
def right (y : a.full) : a.full :=
  (A.last.passive (belt P a.m)).inverse.act
    ((A.transfer.passive (belt P a.m)).inverse.act y)

/-- The common and arc operands are produced by the same sampled
row with its own fixed gate for each test. -/
theorem first (k : Fin P) :
    place a.run a.m s p (FlagReceivers.calculation (a.position k) j) =
      (A.receiver j).left A.left k := by
  refine (PhysicalWindows.first a.m a.paths a.cost a.seed a.chart k j).trans ?_
  change _ = scan k (((WindowReindex.product (leftGate a.paths a.cost j) A.reset).passive
    (belt P a.m)).act A.left)
  rw [WindowReindex.passive_product, left, cancel]

/-- The transfer to the present agrees exactly with the desired
tapped point and has been accounted for once. -/
theorem second (δ : EndpointFlags.Profile W) (hδ : ∀ r, (δ.schedule r).base = 0)
    (y : a.full)
    (hy : y.val = ValuedCenter.center (repeated a.m a.paths j δ P).rep.lat)
    (k : Fin P) (ht : TapPrices.Here (FlagReceivers.tap (a.position k) j δ)) :
    place a.run a.m s p (TapPrices.realize (FlagReceivers.tap (a.position k) j δ)) =
      (A.receiver j).right (A.right y) k := by
  refine (PhysicalWindows.second a.m a.paths a.cost a.seed a.chart j δ hδ y hy k ht).trans ?_
  change _ = (A.transfer.passive (rack a.m)).act
    (scan k ((A.last.passive (belt P a.m)).act (A.right y)))
  rw [right, cancel, ← Gate.commute, cancel]

end Program
end Row

end
end SectionConjecture.LogBound.MarkedWindows
