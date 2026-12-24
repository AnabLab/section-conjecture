import SectionConjecture.LogBound.MarkedWindows.Program
import SectionConjecture.LogBound.FlagReceivers.Pair

/-!
# One enumeration for both marked operands

Theorem 19.1 and Lemma 22.1. Common readings are in source
order. H is in the target order. Keep the actual permutation
on the marked positions without imposing any condition on how
it interacts with the two factors of the enumeration.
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

open FlagReceivers Volume WindowErrors
attribute [local instance] Row.ne Operands.lattice Operands.book Operands.metric Operands.priced

variable {n r : ℕ} {α : Type} {u v : Term α} {R σ : ℝ}
    (a : Fin r → Row b K C i h d P (β.envₚ s p) X)
    (o : Fin n ≃ Fin r × Fin P) (e : Equiv.Perm (Fin n)) (j : Test)
    (A : ∀ t, (a t).Program u v)
    (hn : 0 < n) (hR : 0 < R)

/-- All positions in their original order. -/
def population (k : Fin n) := (a (o k).1).position (o k).2

/-- Both operands at H use the inverse position permutation. -/
def order : Fin n ≃ Fin r × Fin P where
  toFun k := o (FlagReceivers.slot e j k)
  invFun w := if j = .H then e (o.symm w) else o.symm w
  left_inv k := by by_cases h : j = .H <;> simp [FlagReceivers.slot, h]
  right_inv w := by by_cases h : j = .H <;> simp [FlagReceivers.slot, h]

/-- The finite list used by the forward and backward arithmetic tests. -/
def list (k : Fin n) :=
  Local.list (fun t => (A t).receiver j) (order o e j) k

/-- Operands in the actual registers of the arithmetic list. -/
def operands := ValuedWindow.operands (fun k => (list a o e j A k).forward) hn hR

/-- Place a measured position in its corresponding arithmetic register. -/
def locate (k : Fin n) :
    (population a o (FlagReceivers.slot e j k)).run.space W ≃ᵢ
      (operands a o e j A hn hR).X k :=
  PhysicalWindows.place (a (order o e j k).1).run (a (order o e j k).1).m s p

/-- Raw pair on these registers, before any approximation. -/
def pair (δ : EndpointFlags.Profile W) :=
  FlagReceivers.pair e (population a o) δ j _ (locate a o e j A hn hR)

end
end SectionConjecture.LogBound.MarkedWindows
