import SectionConjecture.LogBound.MarkedWindows.Cost
import SectionConjecture.LogBound.MarkedWindows.Full

/-!
# Full input before restoring the reference gates

Section 23.8. Specify precisely which two pre-gate distances
are to be paid in the first approximation.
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

namespace Row

/-- The full reference in physical coordinates. Its membership
in the origin component is proved by the split chart. -/
def target (a : Row b K C i h d P (β.envₚ s p) X) (j : Test)
    (δ : EndpointFlags.Profile W) : a.full :=
  TapPrices.realize (repeated a.m a.paths j δ P).rep

end Row

variable (δ : EndpointFlags.Profile (β.envₚ s p))

/-- Costs on the two original arrays per marking, averaged over
markings with their actual multiplicities. -/
def Paid (R σ : ℝ) : Prop :=
  (∑ t, dist (A t).left (((A t).receiver j).output u) ^ 2 ≤ r * (σ * R) ^ 2) ∧
    ∑ t, dist ((A t).right ((a t).target j δ)) (((A t).receiver j).output v) ^ 2 ≤
      r * (σ * R) ^ 2

/-- From these full costs to the two approximations on the
original marked pair. -/
theorem paid (hδ : ∀ z, (δ.schedule z).base = 0)
    (hy : ∀ t, TapPrices.Here (repeated (a t).m (a t).paths j δ P).rep)
    (ht : ∀ k, TapPrices.Here (tap (population a o k) j δ))
    (hp : Paid a j A δ R σ) :
    (pair a o e j A hn hR δ).Close (OperandTests.compiled _) σ :=
  first a o e j A hn hR δ (fun t => (a t).target j δ) hδ
    (fun t => (hy t).realized) ht hp.1 hp.2

end
end SectionConjecture.LogBound.MarkedWindows
